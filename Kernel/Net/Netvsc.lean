import Kernel.Hw
import Kernel.Hv
import Kernel.Vmbus
import Kernel.Net.Flat

/-! # Pure Lean 4 Hyper-V Synthetic NIC Driver (`NetVSC` / `RNDIS` over `VMBus`)

Universal zero-Linux network driver for Azure Confidential VMs (`Standard_DC2as_v6` AMD SEV-SNP
and `Standard_DC2es_v6` Intel TDX under OpenHCL) and standard Hyper-V Gen2 VMs.

Exposes the exact same batch receive/transmit interface as `Kernel/Net/VirtioNet.lean` and
`Kernel/Net/Gvnic.lean`, so `Kernel/Net/Wire.lean` dispatches seamlessly across all three. -/

namespace Kernel.Net.Netvsc

open Kernel
open Kernel.Vmbus
open Kernel.Net.Flat

def nvspVer61 : UInt32 := 0x00060001
def nvspVer6  : UInt32 := 0x00060000
def nvspVer5  : UInt32 := 0x00050000
def nvspVer4  : UInt32 := 0x00040000
def nvspVer2  : UInt32 := 0x00030002
def nvspVer1  : UInt32 := 0x00000002

def nvspMsgInit              : UInt32 := 1
def nvspMsgInitComplete      : UInt32 := 2
def nvspMsg1SendNdisVer      : UInt32 := 100
def nvspMsg1SendRecvBuf      : UInt32 := 101
def nvspMsg1SendRecvBufComp  : UInt32 := 102
def nvspMsg1SendSendBuf      : UInt32 := 104
def nvspMsg1SendSendBufComp  : UInt32 := 105
def nvspMsg1SendRndisPkt     : UInt32 := 107
def nvspMsg1SendRndisPktComp : UInt32 := 108
def nvspMsg2SendNdisConfig   : UInt32 := 125

def nvspStatSuccess : UInt32 := 1
def recvBufId       : UInt16 := 0xcafe
def sendBufId       : UInt16 := 0xface
def invalidSendIdx  : UInt32 := 0xffffffff
def nvspMsgLen      : Nat    := 42

def rmcData    : UInt32 := 0
def rmcControl : UInt32 := 1

def rndisMsgPacket  : UInt32 := 0x00000001
def rndisMsgInit    : UInt32 := 0x00000002
def rndisMsgInitC   : UInt32 := 0x80000002
def rndisMsgQuery   : UInt32 := 0x00000004
def rndisMsgQueryC  : UInt32 := 0x80000004
def rndisMsgSet     : UInt32 := 0x00000005
def rndisMsgSetC    : UInt32 := 0x80000005

def oidMaxFrameSize  : UInt32 := 0x00010106
def oidPermanentAddr : UInt32 := 0x01010101
def oidPacketFilter  : UInt32 := 0x0001010e
def filterMask       : UInt32 := 0x0000000f -- DIRECTED | MULTICAST | ALL_MULTICAST | BROADCAST

def rxBufPages   : Nat := 128 -- 512 KiB receive buffer
def sendBufPages : Nat := 128 -- 512 KiB chimney send buffer (~85 slots)
def txSlots      : Nat := 32  -- 32 x 4 KiB GPA-Direct fallback slots

private def padNvsp (b : ByteArray) : ByteArray :=
  if b.size >= nvspMsgLen then b.extract 0 nvspMsgLen
  else b ++ Vmbus.zeros (nvspMsgLen - b.size)

def buildNvspInit (minVer maxVer : UInt32) : ByteArray :=
  padNvsp (push32LE (push32LE (push32LE .empty nvspMsgInit) minVer) maxVer)

def buildNvspNdisVer (major minor : UInt32) : ByteArray :=
  padNvsp (push32LE (push32LE (push32LE .empty nvspMsg1SendNdisVer) major) minor)

def buildNvspNdisConfig (mtu : UInt32) : ByteArray :=
  padNvsp (push64LE (push32LE (push32LE (push32LE .empty nvspMsg2SendNdisConfig) mtu) 0) 0)

def buildNvspSendRecvBuf (gpadl : UInt32) (id : UInt16) : ByteArray :=
  padNvsp (push16LE (push32LE (push32LE .empty nvspMsg1SendRecvBuf) gpadl) id)

def buildNvspSendSendBuf (gpadl : UInt32) (id : UInt16) : ByteArray :=
  padNvsp (push16LE (push32LE (push32LE .empty nvspMsg1SendSendBuf) gpadl) id)

def buildNvspSendRndisPkt (chanType : UInt32) (secIdx : UInt32 := invalidSendIdx) (secSize : UInt32 := 0) : ByteArray :=
  padNvsp (push32LE (push32LE (push32LE (push32LE .empty nvspMsg1SendRndisPkt) chanType) secIdx) secSize)

def buildNvspRndisPktComp (status : UInt32) : ByteArray :=
  padNvsp (push32LE (push32LE .empty nvspMsg1SendRndisPktComp) status)

def buildRndisInit (reqId : UInt32) : ByteArray :=
  let b := push32LE (push32LE .empty rndisMsgInit) 24
  let b := push32LE b reqId
  let b := push32LE (push32LE b 1) 0
  push32LE b 0x4000

def buildRndisQuery (reqId oid : UInt32) (infoOff : UInt32 := 20) : ByteArray :=
  let b := push32LE (push32LE .empty rndisMsgQuery) 28
  let b := push32LE (push32LE b reqId) oid
  push32LE (push32LE (push32LE b 0) infoOff) 0

def buildRndisSetU32 (reqId oid val : UInt32) : ByteArray :=
  let b := push32LE (push32LE .empty rndisMsgSet) 32
  let b := push32LE (push32LE b reqId) oid
  let b := push32LE (push32LE (push32LE b 4) 20) 0
  push32LE b val

/-- Wrap an Ethernet frame in a 44-byte `RNDIS_MSG_PACKET` header. -/
def wrapRndisDataPacket (frame : ByteArray) : ByteArray :=
  let totalLen := (44 + frame.size).toUInt32
  let b := push32LE (push32LE .empty rndisMsgPacket) totalLen
  let b := push32LE (push32LE b 36) frame.size.toUInt32
  b ++ Vmbus.zeros 28 ++ frame

/-- Extract Ethernet frame from an `RNDIS_MSG_PACKET`, if valid. -/
def unwrapRndisDataPacket? (raw : ByteArray) : Option ByteArray :=
  if raw.size < 44 || rd32LE raw 0 != rndisMsgPacket then none
  else
    let dataOff := (rd32LE raw 8).toNat
    let dataLen := (rd32LE raw 12).toNat
    let start := 8 + dataOff
    if start + dataLen > raw.size || dataLen < 14 || dataLen > 1514 then none
    else some (raw.extract start (start + dataLen))

structure Card where
  ch : Vmbus.Channel
  rxBuf : UInt64
  rxBufSize : Nat
  sendBuf : UInt64
  sendSecSize : Nat
  sendSecCnt : Nat
  txBase : UInt64
  txBasePfn : UInt64
  macHigh : UInt16
  macLow : UInt32
  mtu : UInt16

structure Rings where
  nextTxSlot : Nat := 0
  nextTransId : UInt64 := 100
  txBusy : Array UInt64 := #[]

/-- Clear the chimney send-buffer slot tracked under transaction ID `tid`. -/
def markTxComp (busy : Array UInt64) (tid : UInt64) : Array UInt64 := Id.run do
  if tid == 0 then return busy
  for i in [0:busy.size] do
    if busy[i]! == tid then
      return busy.set! i 0
  return busy

/-- Find the next free (`0`) chimney send-buffer slot starting cyclically at `start`. -/
def findFreeTxSlot (busy : Array UInt64) (start : Nat) : Option Nat := Id.run do
  let n := busy.size
  if n == 0 then return none
  for k in [0:n] do
    let idx := (start + k) % n
    if busy[idx]! == 0 then return some idx
  return none

private def waitComp (ch : Vmbus.Channel) (wantNvsp : UInt32) (spins : Nat := 8000000) :
    BaseIO (Option ByteArray) := do
  for _ in [0:spins] do
    match ← Vmbus.recvPacket ch with
    | none => Hw.pause
    | some pkt =>
      if pkt.pktType == pktComp || pkt.pktType == pktDataInband then
        let body := pkt.raw.extract pkt.offBytes pkt.raw.size
        if body.size >= 4 && rd32LE body 0 == wantNvsp then
          return some body
  return none

private def sendControlRndis (ch : Vmbus.Channel) (sendBuf : UInt64) (sendSecSize secIdx : Nat)
    (txSlotAddr txSlotPfn : UInt64) (transId : UInt64) (rndisMsg : ByteArray)
    (rxBuf : UInt64) (rxBufSize : Nat) (wantRndisType : UInt32) : BaseIO (Except String ByteArray) := do
  let ok ←
    if sendSecSize >= rndisMsg.size && sendBuf != 0 then
      let dst := sendBuf + (secIdx * sendSecSize).toUInt64
      Hw.store dst rndisMsg
      let nvsp := buildNvspSendRndisPkt rmcControl secIdx.toUInt32 rndisMsg.size.toUInt32
      Vmbus.sendInband ch pktFlagCompletionReq transId nvsp
    else
      Hw.store txSlotAddr rndisMsg
      let nvsp := buildNvspSendRndisPkt rmcControl
      Vmbus.sendGpaDirect ch pktFlagCompletionReq transId rndisMsg.size.toUInt32 0 txSlotPfn nvsp
  if !ok then return .error "VMBus TX ring full sending RNDIS control"
  let mut seen := ""
  for _ in [0:40000000] do
    match ← Vmbus.recvPacket ch with
    | none => Hw.pause
    | some pkt =>
      if pkt.pktType == pktDataUsingXferPages && pkt.raw.size >= 24 then
        let rangeCnt := (rd32LE pkt.raw 20).toNat
        let mut found : Option ByteArray := none
        for i in [0:rangeCnt] do
          let roff := 24 + i * 8
          if roff + 8 <= pkt.raw.size then
            let cnt := (rd32LE pkt.raw roff).toNat
            let off := (rd32LE pkt.raw (roff + 4)).toNat
            if off + cnt <= rxBufSize && cnt >= 8 then
              let data ← Hw.load (rxBuf + off.toUInt64) cnt.toUSize
              let rt := rd32LE data 0
              let st := if cnt >= 12 then rd32LE data 8 else 0
              if seen.length < 180 then
                seen := seen ++ s!"[xp:0x{Nat.toDigits 16 rt.toNat |> String.ofList}/sz={cnt}/w2=0x{Nat.toDigits 16 st.toNat |> String.ofList}]"
              if rt == wantRndisType && found.isNone then
                found := some data
        let _ ← Vmbus.sendComp ch pkt.transId (buildNvspRndisPktComp nvspStatSuccess)
        if let some hit := found then return .ok hit
      else
        if seen.length < 180 then
          let body := pkt.raw.extract pkt.offBytes pkt.raw.size
          let nt := if body.size >= 4 then rd32LE body 0 else 0
          let st := if body.size >= 8 then rd32LE body 4 else 0
          seen := seen ++ s!"[pt={pkt.pktType}:tid={pkt.transId}:nt={nt}:st={st}]"
  let txW ← Hw.load32 ch.txRing
  let txR ← Hw.load32 (ch.txRing + 4)
  let rxW ← Hw.load32 ch.rxRing
  let rxR ← Hw.load32 (ch.rxRing + 4)
  return .error s!"RNDIS control timeout (want=0x{Nat.toDigits 16 wantRndisType.toNat |> String.ofList} sec={sendSecSize} tx={txW}/{txR} rx={rxW}/{rxR} seen={seen})"

/-- Bring up Hyper-V VMBus + NetVSC + RNDIS synthetic NIC. -/
def start : BaseIO (Except String (Card × Rings × String)) := do
  let (ch, vmbusNote) ← match ← Vmbus.connectNic with
    | .ok r => pure r
    | .error e => return .error e

  -- 1. Negotiate NVSP version (Azure CVM requires NVSP 6.1 = 0x60001)
  let mut nvspVer : UInt32 := 0
  let mut transId : UInt64 := 1
  let mut nvTrace := ""
  for ver in #[nvspVer61, nvspVer6, nvspVer5, nvspVer4, nvspVer2, nvspVer1] do
    if nvspVer == 0 then
      let _ ← Vmbus.sendInband ch pktFlagCompletionReq transId (buildNvspInit ver ver)
      transId := transId + 1
      match ← waitComp ch nvspMsgInitComplete with
      | some body =>
        let st := if body.size >= 16 then rd32LE body 12 else 0xffffffff
        nvTrace := nvTrace ++ s!"[0x{Nat.toDigits 16 ver.toNat |> String.ofList}:st={st}]"
        if body.size >= 16 && st == nvspStatSuccess then
          nvspVer := ver
      | none =>
        let txW ← Hw.load32 ch.txRing
        let txR ← Hw.load32 (ch.txRing + 4)
        let rxW ← Hw.load32 ch.rxRing
        let rxR ← Hw.load32 (ch.rxRing + 4)
        nvTrace := nvTrace ++ s!"[0x{Nat.toDigits 16 ver.toNat |> String.ofList}:to tx={txW}/{txR} rx={rxW}/{rxR}]"
  if nvspVer == 0 then
    return .error s!"NetVSC NVSP_INIT failed {nvTrace} ({vmbusNote})"

  -- 2. Send NDIS config (MTU 1500 + 14B Ethernet header = 1514) before NDIS version 6.30
  if nvspVer >= nvspVer2 then
    let _ ← Vmbus.sendInband ch 0 transId (buildNvspNdisConfig 1514)
    transId := transId + 1
  let _ ← Vmbus.sendInband ch 0 transId (buildNvspNdisVer 6 30)
  transId := transId + 1

  -- 3. Allocate RX buffer + chimney Send buffer + GPADL registrations
  let rxBufSize := rxBufPages * 4096
  let sendBufSize := sendBufPages * 4096
  let rxBuf ← Hw.alloc rxBufSize.toUSize
  let sendBuf ← Hw.alloc sendBufSize.toUSize
  let txBase ← Hw.alloc (txSlots * 4096).toUSize
  if rxBuf == 0 || sendBuf == 0 || txBase == 0 then
    return .error "NetVSC buffer alloc failed"

  let rxGpadl := ch.nextGpadl
  match ← Vmbus.establishGpadl ch.msgConnId ch.childRelId rxGpadl rxBuf rxBufPages with
  | .error e => return .error s!"NetVSC RX GPADL failed: {e}"
  | .ok () => pure ()
  let _ ← Vmbus.sendInband ch pktFlagCompletionReq transId (buildNvspSendRecvBuf rxGpadl recvBufId)
  transId := transId + 1
  match ← waitComp ch nvspMsg1SendRecvBufComp with
  | none => return .error "NetVSC SEND_RECV_BUF timeout"
  | some body =>
    if body.size < 8 || rd32LE body 4 != nvspStatSuccess then
      return .error s!"NetVSC SEND_RECV_BUF rejected (status={rd32LE body 4})"

  let sendGpadl := rxGpadl + 1
  let mut sendSecSize : Nat := 0
  let mut sendSecCnt : Nat := 0
  match ← Vmbus.establishGpadl ch.msgConnId ch.childRelId sendGpadl sendBuf sendBufPages with
  | .ok () =>
    let _ ← Vmbus.sendInband ch pktFlagCompletionReq transId (buildNvspSendSendBuf sendGpadl sendBufId)
    transId := transId + 1
    match ← waitComp ch nvspMsg1SendSendBufComp with
    | some body =>
      if body.size >= 12 && rd32LE body 4 == nvspStatSuccess then
        let ss := (rd32LE body 8).toNat
        if ss >= 2048 && ss <= sendBufSize then
          sendSecSize := ss
          sendSecCnt := sendBufSize / ss
    | none => pure ()
  | .error _ => pure ()

  let txBasePfn ← Hv.sharedPfn txBase

  -- 4. RNDIS Initialize
  match ← sendControlRndis ch sendBuf sendSecSize 0 txBase txBasePfn transId
      (buildRndisInit 1) rxBuf rxBufSize rndisMsgInitC with
  | .error e => return .error s!"RNDIS_INIT failed: {e}"
  | .ok resp =>
    if resp.size < 16 || rd32LE resp 12 != 0 then
      return .error s!"RNDIS_INIT status={rd32LE resp 12}"
  transId := transId + 1

  -- 5. RNDIS Query Permanent MAC Address (OID_802_3_PERMANENT_ADDRESS)
  let macResp ← match ← sendControlRndis ch sendBuf sendSecSize 1 (txBase + 4096) (txBasePfn + 1) transId
      (buildRndisQuery 2 oidPermanentAddr 20) rxBuf rxBufSize rndisMsgQueryC with
    | .ok r => pure r
    | .error e1 =>
      transId := transId + 1
      match ← sendControlRndis ch sendBuf sendSecSize 2 (txBase + 8192) (txBasePfn + 2) transId
          (buildRndisQuery 3 oidPermanentAddr 0) rxBuf rxBufSize rndisMsgQueryC with
      | .ok r => pure r
      | .error e2 => return .error s!"RNDIS_QUERY MAC failed: {e1} | alt0: {e2}"
  transId := transId + 1
  if macResp.size < 24 || rd32LE macResp 12 != 0 then
    return .error s!"RNDIS_QUERY MAC rejected (status={rd32LE macResp 12})"
  let infoLen := (rd32LE macResp 16).toNat
  let infoOff := (rd32LE macResp 20).toNat
  let macStart := 8 + infoOff
  if infoLen < 6 || macStart + 6 > macResp.size then
    return .error "RNDIS_QUERY MAC short payload"
  let macHigh : UInt16 := (macResp[macStart]!.toUInt16 <<< 8) ||| macResp[macStart + 1]!.toUInt16
  let macLow : UInt32 := (macResp[macStart + 2]!.toUInt32 <<< 24)
    ||| (macResp[macStart + 3]!.toUInt32 <<< 16)
    ||| (macResp[macStart + 4]!.toUInt32 <<< 8)
    ||| macResp[macStart + 5]!.toUInt32

  -- 6. RNDIS Set Packet Filter (directed + broadcast + multicast)
  match ← sendControlRndis ch sendBuf sendSecSize 3 (txBase + 12288) (txBasePfn + 3) transId
      (buildRndisSetU32 4 oidPacketFilter filterMask) rxBuf rxBufSize rndisMsgSetC with
  | .error e => return .error s!"RNDIS_SET filter failed: {e}"
  | .ok resp =>
    if resp.size < 16 || rd32LE resp 12 != 0 then
      return .error s!"RNDIS_SET filter rejected (status={rd32LE resp 12})"
  transId := transId + 1

  let card : Card := {
    ch := { ch with nextGpadl := sendGpadl + 1 }
    rxBuf
    rxBufSize
    sendBuf
    sendSecSize
    sendSecCnt
    txBase
    txBasePfn
    macHigh
    macLow
    mtu := 1500
  }
  return .ok (card, { nextTxSlot := if sendSecCnt > 4 then 4 else 0, nextTransId := transId, txBusy := Array.replicate sendSecCnt 0 },
    s!"nvsp=0x{Nat.toDigits 16 nvspVer.toNat |> String.ofList} ssec={sendSecSize}x{sendSecCnt} {vmbusNote}")

/-- Drain all currently available Ethernet frames from the VMBus RX ring into `batch`,
while recycling completed chimney send-buffer slots from `VM_PKT_COMP`. -/
def receive (card : @& Card) (rings : Rings) (scratch batch : ByteArray) :
    BaseIO (Rings × ByteArray × ByteArray × USize) := do
  let mut out := batch
  let mut written : USize := 0
  let mut busy := rings.txBusy
  let mut dataPkts : Nat := 0
  let compPayload := buildNvspRndisPktComp nvspStatSuccess
  for _ in [0:256] do
    if dataPkts >= 64 then break
    match ← Vmbus.recvPacket card.ch with
    | none => break
    | some pkt =>
      if pkt.pktType == pktDataUsingXferPages && pkt.raw.size >= 24 then
        dataPkts := dataPkts + 1
        let rangeCnt := (rd32LE pkt.raw 20).toNat
        for i in [0:rangeCnt] do
          let roff := 24 + i * 8
          if roff + 8 <= pkt.raw.size then
            let cnt := (rd32LE pkt.raw roff).toNat
            let off := (rd32LE pkt.raw (roff + 4)).toNat
            if off + cnt <= card.rxBufSize && cnt >= 44 then
              let data ← Hw.load (card.rxBuf + off.toUInt64) cnt.toUSize
              if let some frame := unwrapRndisDataPacket? data then
                let fn := frame.usize
                if written + 2 + fn <= out.usize then
                  out := Flat.wr16 out written fn.toUInt16
                  out := frame.copySlice 0 out (written + 2).toNat fn.toNat
                  written := written + 2 + fn
        let _ ← Vmbus.sendComp card.ch pkt.transId compPayload
      else if pkt.pktType == pktComp then
        busy := markTxComp busy pkt.transId
  return ({ rings with txBusy := busy }, scratch, out, written)

/-- Transmit all Ethernet frames gathered in `tx` outbox (`Flat.outbox` layout). -/
def transmit (card : @& Card) (rings : Rings) (scratch : ByteArray) (tx : @& ByteArray) :
    BaseIO (Rings × ByteArray) := do
  let limit := Flat.written tx
  let mut at_ : USize := 8
  let mut slot := rings.nextTxSlot
  let mut tid := rings.nextTransId
  let mut busy := rings.txBusy
  let useChimney := card.sendSecSize >= 2048 && card.sendSecCnt > 0 && card.sendBuf != 0
  let slotCount := if useChimney then card.sendSecCnt else txSlots
  while at_ + 2 <= limit do
    let fn := (Flat.rd16 tx at_).toUSize
    if at_ + 2 + fn > limit then break
    if fn >= 14 && fn <= 1514 then
      let frame := tx.extract (at_ + 2).toNat (at_ + 2 + fn).toNat
      let rndis := wrapRndisDataPacket frame
      if useChimney then
        let chosen := match findFreeTxSlot busy slot with
          | some freeIdx => freeIdx
          | none => slot
        let dst := card.sendBuf + (chosen * card.sendSecSize).toUInt64
        Hw.store dst rndis
        let nvsp := buildNvspSendRndisPkt rmcData chosen.toUInt32 rndis.size.toUInt32
        let mut sent := false
        for _ in [0:1000] do
          if ← Vmbus.sendInband card.ch pktFlagCompletionReq tid nvsp then
            sent := true
            break
          Hw.pause
        if sent && chosen < busy.size then
          busy := busy.set! chosen tid
        slot := (chosen + 1) % slotCount
      else
        let nvsp := buildNvspSendRndisPkt rmcData
        let slotAddr := card.txBase + (slot * 4096).toUInt64
        let slotPfn := card.txBasePfn + slot.toUInt64
        Hw.store slotAddr rndis
        for _ in [0:1000] do
          if ← Vmbus.sendGpaDirect card.ch pktFlagCompletionReq tid rndis.size.toUInt32 0 slotPfn nvsp then
            break
          Hw.pause
        slot := (slot + 1) % slotCount
      tid := tid + 1
    at_ := at_ + 2 + fn
  return ({ nextTxSlot := slot, nextTransId := tid, txBusy := busy }, scratch)

end Kernel.Net.Netvsc

import Kernel.Hw
import Kernel.Hv

/-! # Pure Lean 4 Hyper-V VMBus Client

Implements VMBus protocol negotiation (5.2 / 5.1 / 5.0 / 4.1), channel offer discovery,
GPADL registration (header + body continuation), channel opening, and circular TX/RX
ring-buffer framing over the bounds-checked `Kernel.Hw` shared arena and `Kernel.Hv`
SynIC primitives. -/

namespace Kernel.Vmbus

open Kernel

def msgOfferChannel       : UInt32 := 1
def msgRequestOffers      : UInt32 := 3
def msgAllOffersDelivered : UInt32 := 4
def msgOpenChannel        : UInt32 := 5
def msgOpenChannelResult  : UInt32 := 6
def msgGpadlHeader        : UInt32 := 8
def msgGpadlBody          : UInt32 := 9
def msgGpadlCreated       : UInt32 := 10
def msgInitiateContact    : UInt32 := 14
def msgVersionResponse    : UInt32 := 15
def msgUnload             : UInt32 := 16
def msgUnloadResponse     : UInt32 := 17

def connIdV4 : UInt32 := 4
def connIdV1 : UInt32 := 1

def verWin10V52 : UInt32 := 0x00050002
def verWin10V51 : UInt32 := 0x00050001
def verWin10V50 : UInt32 := 0x00050000
def verWin10V41 : UInt32 := 0x00040001

def pktDataInband         : UInt16 := 0x0006
def pktDataUsingGpaDirect : UInt16 := 0x0009
def pktDataUsingXferPages : UInt16 := 0x0007
def pktComp               : UInt16 := 0x000b

def pktFlagCompletionReq  : UInt16 := 0x0001

/-- Hyper-V Synthetic Network Adapter GUID `{f8615163-df3e-46c5-913f-f2d2f965ed0e}`. -/
def nicGuid : ByteArray := ⟨#[
  0x63, 0x51, 0x61, 0xf8, 0x3e, 0xdf, 0xc5, 0x46,
  0x91, 0x3f, 0xf2, 0xd2, 0xf9, 0x65, 0xed, 0x0e
]⟩

@[inline] def rd16LE (b : ByteArray) (i : Nat) : UInt16 :=
  if i + 2 > b.size then 0
  else b[i]!.toUInt16 ||| (b[i + 1]!.toUInt16 <<< 8)

@[inline] def rd32LE (b : ByteArray) (i : Nat) : UInt32 :=
  if i + 4 > b.size then 0
  else b[i]!.toUInt32 ||| (b[i + 1]!.toUInt32 <<< 8) ||| (b[i + 2]!.toUInt32 <<< 16) ||| (b[i + 3]!.toUInt32 <<< 24)

@[inline] def rd64LE (b : ByteArray) (i : Nat) : UInt64 :=
  (rd32LE b i).toUInt64 ||| ((rd32LE b (i + 4)).toUInt64 <<< 32)

def push16LE (b : ByteArray) (v : UInt16) : ByteArray :=
  b.push v.toUInt8 |>.push (v >>> 8).toUInt8

def push32LE (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8

def push64LE (b : ByteArray) (v : UInt64) : ByteArray :=
  push32LE (push32LE b v.toUInt32) (v >>> 32).toUInt32

def zeros (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n 0)

def pad8 (b : ByteArray) : ByteArray :=
  let rem := b.size % 8
  if rem == 0 then b else b ++ zeros (8 - rem)

/-- Build `CHANNELMSG_UNLOAD` (8 bytes). -/
def buildUnload : ByteArray :=
  push32LE (push32LE .empty msgUnload) 0

/-- Build `CHANNELMSG_INITIATE_CONTACT` (40 bytes). -/
def buildInitiateContact (version : UInt32) (sint : UInt8) (intPageOrZero mon1 mon2 : UInt64) : ByteArray :=
  let field16 : UInt64 :=
    if version >= verWin10V50 then sint.toUInt64 else intPageOrZero
  let b := push32LE (push32LE .empty msgInitiateContact) 0
  let b := push32LE (push32LE b version) 0
  let b := push64LE b field16
  let b := push64LE b mon1
  push64LE b mon2

/-- Build `CHANNELMSG_REQUESTOFFERS` (8 bytes). -/
def buildRequestOffers : ByteArray :=
  push32LE (push32LE .empty msgRequestOffers) 0

/-- Parsed VMBus channel offer. -/
structure Offer where
  ifType : ByteArray
  childRelId : UInt32
  connId : UInt32
  isDedicated : Bool
  deriving BEq

/-- Parse `CHANNELMSG_OFFERCHANNEL`. -/
def parseOffer? (msg : ByteArray) : Option Offer :=
  if msg.size < 196 || rd32LE msg 0 != msgOfferChannel then none
  else some {
    ifType := msg.extract 8 24
    childRelId := rd32LE msg 184
    connId := rd32LE msg 192
    isDedicated := (rd16LE msg 190 &&& 1) != 0
  }

/-- Build `CHANNELMSG_GPADL_HEADER` + zero or more `CHANNELMSG_GPADL_BODY` messages for
a contiguous page run `[startPfn, startPfn + numPages)`. -/
def buildGpadlMessages (childRelId gpadlHandle : UInt32) (startPfn : UInt64) (numPages : Nat) :
    Array ByteArray := Id.run do
  let byteCount := (numPages * 4096).toUInt32
  let rangeBufLen := (8 + numPages * 8).toUInt16
  let firstBatch := min numPages 26
  let mut hdr := push32LE (push32LE .empty msgGpadlHeader) 0
  hdr := push32LE hdr childRelId
  hdr := push32LE hdr gpadlHandle
  hdr := push16LE hdr rangeBufLen
  hdr := push16LE hdr 1
  hdr := push32LE hdr byteCount
  hdr := push32LE hdr 0
  for i in [0:firstBatch] do
    hdr := push64LE hdr (startPfn + i.toUInt64)
  let mut msgs : Array ByteArray := #[hdr]
  let mut idx := firstBatch
  while idx < numPages do
    let batch := min (numPages - idx) 28
    let mut body := push32LE (push32LE .empty msgGpadlBody) 0
    body := push32LE body 0
    body := push32LE body gpadlHandle
    for i in [0:batch] do
      body := push64LE body (startPfn + (idx + i).toUInt64)
    msgs := msgs.push body
    idx := idx + batch
  return msgs

/-- Build `CHANNELMSG_OPENCHANNEL` (148 bytes). -/
def buildOpenChannel (childRelId openId ringGpadl downstreamPageOffset : UInt32) : ByteArray :=
  let b := push32LE (push32LE .empty msgOpenChannel) 0
  let b := push32LE b childRelId
  let b := push32LE b openId
  let b := push32LE b ringGpadl
  let b := push32LE b 0 -- target_vp = 0
  let b := push32LE b downstreamPageOffset
  b ++ zeros 120

/-- Build an in-band VMBus ring packet (`VM_PKT_DATA_INBAND` or `VM_PKT_COMP`). -/
def buildRingPacket (pktType : UInt16) (flags : UInt16) (transId : UInt64) (payload : ByteArray) : ByteArray :=
  let body := pad8 payload
  let len8 := ((16 + body.size) / 8).toUInt16
  let hdr := push16LE (push16LE (push16LE (push16LE .empty pktType) 2) len8) flags
  push64LE hdr transId ++ body

/-- Build a single-page-range GPA-Direct VMBus ring packet (`VM_PKT_DATA_USING_GPA_DIRECT`). -/
def buildGpaDirectPacket (flags : UInt16) (transId : UInt64)
    (bufLen bufOffset : UInt32) (pfn : UInt64) (payload : ByteArray) : ByteArray :=
  -- Header: vmpacket_descriptor (16) + reserved (4) + range_cnt (4) + hv_page_buffer (16) = 40 bytes (offset8 = 5)
  let body := pad8 payload
  let len8 := ((40 + body.size) / 8).toUInt16
  let hdr := push16LE (push16LE (push16LE (push16LE .empty pktDataUsingGpaDirect) 5) len8) flags
  let hdr := push64LE hdr transId
  let hdr := push32LE (push32LE hdr 0) 1
  let hdr := push32LE (push32LE hdr bufLen) bufOffset
  let hdr := push64LE hdr pfn
  hdr ++ body

/-- Parsed packet read from the RX ring buffer. -/
structure RxPacket where
  pktType : UInt16
  offBytes : Nat
  flags : UInt16
  transId : UInt64
  raw : ByteArray
  deriving BEq

/-- Opened VMBus channel handle. -/
structure Channel where
  msgConnId : UInt32
  childRelId : UInt32
  sigConnId : UInt32
  txRing : UInt64
  txSize : UInt32
  rxRing : UInt64
  rxSize : UInt32
  nextGpadl : UInt32

private def postRetry (connId : UInt32) (payload : ByteArray) : BaseIO UInt32 := do
  let mut st : UInt32 := 0xffff
  for _ in [0:100] do
    st ← Hv.postMessage connId 1 payload
    if st == 0 then return 0
    for _ in [0:2000] do Hw.pause
  return st

private def pollWait (spins : Nat := 2000000) : BaseIO (Option ByteArray) := do
  for _ in [0:spins] do
    let m ← Hv.pollMessage
    if !m.isEmpty then return some m
    Hw.pause
  return none

private def drainMessages : BaseIO Unit := do
  for _ in [0:64] do
    let m ← Hv.pollMessage
    if m.isEmpty then break

/-- Establish a GPADL for a contiguous buffer in the shared arena. -/
def establishGpadl (msgConnId childRelId gpadlHandle : UInt32) (bufAddr : UInt64) (numPages : Nat) :
    BaseIO (Except String Unit) := do
  let startPfn ← Hv.sharedPfn bufAddr
  let msgs := buildGpadlMessages childRelId gpadlHandle startPfn numPages
  for m in msgs do
    let st ← postRetry msgConnId m
    if st != 0 then
      return .error s!"VMBus GPADL post failed (status={st})"
  for _ in [0:64] do
    match ← pollWait with
    | none => return .error "VMBus GPADL_CREATED timeout"
    | some rsp =>
      let mt := rd32LE rsp 0
      if mt == msgGpadlCreated then
        let st := rd32LE rsp 16
        if st == 0 then return .ok ()
        else return .error s!"VMBus GPADL creation failed (status={st})"
  return .error "VMBus GPADL_CREATED not received"

/-- Connect to VMBus (unloading any prior UEFI connection), discover the synthetic NIC offer,
allocate TX/RX rings, and open the channel. -/
def connectNic (txPages rxPages : Nat := 16) : BaseIO (Except String (Channel × String)) := do
  if !(← Hv.init) then
    let d ← Hv.diag
    if d.isEmpty then return .error "not on Hyper-V"
    else return .error s!"Hv.init failed ({d})"
  let diag ← Hv.diag
  drainMessages

  -- Cleanly unload any VMBus connection left open by UEFI storage/network drivers.
  let unload := buildUnload
  for cid in #[connIdV4, connIdV1] do
    let st ← Hv.postMessage cid 1 unload
    if st == 0 then
      let _ ← pollWait 300000
      break
  drainMessages

  let intPage ← Hw.alloc 4096
  let mon1 ← Hw.alloc 4096
  let mon2 ← Hw.alloc 4096
  if intPage == 0 || mon1 == 0 || mon2 == 0 then
    return .error s!"VMBus monitor alloc failed ({diag})"

  let mut negotiated := false
  let mut msgConnId : UInt32 := connIdV1
  let mut usedVer : UInt32 := 0
  let mut trace := ""
  let sbound ← Hv.sharedBoundary
  for (ver, initCid) in #[(verWin10V52, connIdV4), (verWin10V51, connIdV4), (verWin10V50, connIdV4), (verWin10V41, connIdV1)] do
    if !negotiated then
      let msg := buildInitiateContact ver 2 (intPage ||| sbound) (mon1 ||| sbound) (mon2 ||| sbound)
      let st ← postRetry initCid msg
      if st == 0 then
        match ← pollWait with
        | some rsp =>
          let rmt := rd32LE rsp 0
          let rsup := if rsp.size > 8 then rsp[8]!.toNat else 0
          trace := trace ++ s!"[v{ver >>> 16}.{ver &&& 0xffff} c{initCid}:st=0 mt={rmt} sup={rsup}]"
          if rmt == msgVersionResponse && rsp.size >= 16 && rsp[8]! != 0 then
            negotiated := true
            usedVer := ver
            msgConnId := if ver >= verWin10V50 then rd32LE rsp 12 else connIdV1
        | none =>
          trace := trace ++ s!"[v{ver >>> 16}.{ver &&& 0xffff} c{initCid}:st=0 to]"
      else
        trace := trace ++ s!"[v{ver >>> 16}.{ver &&& 0xffff} c{initCid}:st={st}]"
  if !negotiated then
    let d2 ← Hv.diag
    return .error s!"VMBus INITIATE_CONTACT failed {trace} ({d2})"

  let reqSt ← postRetry msgConnId buildRequestOffers
  if reqSt != 0 then
    return .error s!"VMBus REQUESTOFFERS failed (status={reqSt}, {diag})"

  let mut nicOffer : Option Offer := none
  let mut offerCount : Nat := 0
  for _ in [0:128] do
    match ← pollWait with
    | none => break
    | some rsp =>
      let mt := rd32LE rsp 0
      if mt == msgAllOffersDelivered then break
      else if mt == msgOfferChannel then
        offerCount := offerCount + 1
        if let some off := parseOffer? rsp then
          if off.ifType == nicGuid && nicOffer.isNone then
            nicOffer := some off
  let some off := nicOffer
    | return .error s!"VMBus found {offerCount} offers, no synthetic NIC ({diag})"

  let totalRingPages := 1 + txPages + 1 + rxPages
  let ringAddr ← Hw.alloc (totalRingPages * 4096).toUSize
  if ringAddr == 0 then
    return .error "VMBus ring alloc failed"

  let ringGpadl : UInt32 := 0x000e1e10
  match ← establishGpadl msgConnId off.childRelId ringGpadl ringAddr totalRingPages with
  | .error e => return .error s!"{e} ({diag})"
  | .ok () => pure ()

  let txRing := ringAddr
  let rxRing := ringAddr + ((1 + txPages) * 4096).toUInt64
  -- Mask RX interrupts since we poll.
  Hw.store32 (rxRing + 8) 1

  let openMsg := buildOpenChannel off.childRelId 1 ringGpadl (1 + txPages).toUInt32
  let openSt ← postRetry msgConnId openMsg
  if openSt != 0 then
    return .error s!"VMBus OPENCHANNEL post failed (status={openSt})"

  let mut opened := false
  for _ in [0:64] do
    match ← pollWait with
    | none => break
    | some rsp =>
      if rd32LE rsp 0 == msgOpenChannelResult then
        if rd32LE rsp 16 == 0 then opened := true
        break
  if !opened then
    return .error s!"VMBus OPENCHANNEL rejected ({diag})"

  let ch : Channel := {
    msgConnId
    childRelId := off.childRelId
    sigConnId := off.connId
    txRing
    txSize := (txPages * 4096).toUInt32
    rxRing
    rxSize := (rxPages * 4096).toUInt32
    nextGpadl := ringGpadl + 1
  }
  return .ok (ch, s!"vmbus v{usedVer >>> 16}.{usedVer &&& 0xffff} relid={off.childRelId} conn={off.connId} ded={off.isDedicated} offers={offerCount} ({diag})")

private def ringWriteBytes (dataBase : UInt64) (ringSize : Nat) (pos : Nat) (bytes : ByteArray) : BaseIO Unit := do
  let n := bytes.size
  if pos + n <= ringSize then
    Hw.store (dataBase + pos.toUInt64) bytes
  else
    let first := ringSize - pos
    Hw.storeFrom (dataBase + pos.toUInt64) bytes 0 first.toUSize
    Hw.storeFrom dataBase bytes first.toUSize (n - first).toUSize

private def ringReadBytes (dataBase : UInt64) (ringSize : Nat) (pos n : Nat) : BaseIO ByteArray := do
  if pos + n <= ringSize then
    Hw.load (dataBase + pos.toUInt64) n.toUSize
  else
    let first := ringSize - pos
    let a ← Hw.load (dataBase + pos.toUInt64) first.toUSize
    let b ← Hw.load dataBase (n - first).toUSize
    return a ++ b

/-- Enqueue a framed VMBus packet (already padded to 8 bytes) onto the TX ring and signal host. -/
def sendRaw (ch : Channel) (pkt : ByteArray) : BaseIO Bool := do
  let ringSize := ch.txSize.toNat
  let writeIdx := (← Hw.load32 ch.txRing).toNat
  let readIdx := (← Hw.load32 (ch.txRing + 4)).toNat
  let avail := if writeIdx >= readIdx then ringSize - (writeIdx - readIdx) else readIdx - writeIdx
  let need := pkt.size + 8
  if need + 8 > avail then return false
  let full := push64LE pkt (writeIdx.toUInt64 <<< 32)
  ringWriteBytes (ch.txRing + 4096) ringSize writeIdx full
  let nextIdx := (writeIdx + need) % ringSize
  Hw.store32 ch.txRing nextIdx.toUInt32
  Hv.signalEvent ch.sigConnId
  return true

def sendInband (ch : Channel) (flags : UInt16) (transId : UInt64) (payload : ByteArray) : BaseIO Bool :=
  sendRaw ch (buildRingPacket pktDataInband flags transId payload)

def sendComp (ch : Channel) (transId : UInt64) (payload : ByteArray) : BaseIO Bool :=
  sendRaw ch (buildRingPacket pktComp 0 transId payload)

def sendGpaDirect (ch : Channel) (flags : UInt16) (transId : UInt64)
    (bufLen bufOffset : UInt32) (pfn : UInt64) (payload : ByteArray) : BaseIO Bool :=
  sendRaw ch (buildGpaDirectPacket flags transId bufLen bufOffset pfn payload)

/-- Pop the next packet from the RX ring, or `none` if empty. -/
def recvPacket (ch : Channel) : BaseIO (Option RxPacket) := do
  let ringSize := ch.rxSize.toNat
  let writeIdx := (← Hw.load32 ch.rxRing).toNat
  let readIdx := (← Hw.load32 (ch.rxRing + 4)).toNat
  if writeIdx == readIdx then return none
  let dataBase := ch.rxRing + 4096
  let desc ← ringReadBytes dataBase ringSize readIdx 16
  let pktType := rd16LE desc 0
  let off8 := (rd16LE desc 2).toNat
  let len8 := (rd16LE desc 4).toNat
  let flags := rd16LE desc 6
  let transId := rd64LE desc 8
  let pktBytes := len8 * 8
  if len8 < 2 || off8 > len8 || pktBytes + 8 > ringSize then
    -- Corrupt descriptor from host: skip to writeIdx to stay alive.
    Hw.store32 (ch.rxRing + 4) writeIdx.toUInt32
    return none
  let raw ← ringReadBytes dataBase ringSize readIdx pktBytes
  let nextIdx := (readIdx + pktBytes + 8) % ringSize
  Hw.store32 (ch.rxRing + 4) nextIdx.toUInt32
  let pending ← Hw.load32 (ch.rxRing + 12)
  if pending != 0 then Hv.signalEvent ch.sigConnId
  return some { pktType, offBytes := off8 * 8, flags, transId, raw }

end Kernel.Vmbus

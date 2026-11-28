import Kernel.Vmbus
import Kernel.Net.Netvsc

open Kernel.Vmbus
open Kernel.Net.Netvsc

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"FAIL: {name}")

def main : IO Unit := do
  -- 1. VMBus Initiate Contact v5.2 vs v4.1 layout
  let c52 := buildInitiateContact verWin10V52 2 0 0x10000 0x11000
  check "initiate_contact size == 40" (c52.size == 40)
  check "initiate_contact msgtype == 14" (rd32LE c52 0 == msgInitiateContact)
  check "initiate_contact ver == 5.2" (rd32LE c52 8 == verWin10V52)
  check "initiate_contact sint == 2" (c52[16]! == 2)
  check "initiate_contact mon1 == 0x10000" (rd64LE c52 24 == 0x10000)
  check "initiate_contact mon2 == 0x11000" (rd64LE c52 32 == 0x11000)

  -- 2. GPADL header + body fragmentation (e.g., 128 pages -> 26 + 28 + 28 + 28 + 18 = 5 msgs)
  let gpadl := buildGpadlMessages 7 0x1234 0x5000 128
  check "gpadl 128 pages -> 5 messages" (gpadl.size == 5)
  check "gpadl hdr type == 8" (rd32LE gpadl[0]! 0 == msgGpadlHeader)
  check "gpadl hdr size == 28 + 26*8" (gpadl[0]!.size == 28 + 26 * 8)
  check "gpadl hdr first pfn" (rd64LE gpadl[0]! 28 == 0x5000)
  check "gpadl body1 type == 9" (rd32LE gpadl[1]! 0 == msgGpadlBody)
  check "gpadl body1 first pfn == 0x501a" (rd64LE gpadl[1]! 16 == 0x5000 + 26)
  check "gpadl last body size == 16 + 18*8" (gpadl[4]!.size == 16 + 18 * 8)
  check "gpadl last pfn == 0x507f" (rd64LE gpadl[4]! (16 + 17 * 8) == 0x5000 + 127)

  -- 3. Offer parsing & NIC GUID matching
  let mut offerMsg := push32LE (push32LE .empty msgOfferChannel) 0 ++ nicGuid ++ Kernel.Vmbus.zeros (196 - 24)
  -- set child_relid at 184, is_dedicated at 190, conn_id at 192
  offerMsg := offerMsg.extract 0 184
    ++ push32LE .empty 42
    ++ Kernel.Vmbus.zeros 2
    ++ push16LE .empty 1
    ++ push32LE .empty 0x200042
  match parseOffer? offerMsg with
  | none => check "parseOffer? succeeded" false
  | some off =>
    check "offer ifType == nicGuid" (off.ifType == nicGuid)
    check "offer childRelId == 42" (off.childRelId == 42)
    check "offer isDedicated" off.isDedicated
    check "offer connId == 0x200042" (off.connId == 0x200042)

  -- 4. GPA-Direct packet framing
  let nvsp := buildNvspSendRndisPkt rmcData
  check "nvsp msg len == 42" (nvsp.size == 42)
  let gpaPkt := buildGpaDirectPacket pktFlagCompletionReq 99 100 0 0xabc nvsp
  check "gpaDirect len == 88" (gpaPkt.size == 88)
  check "gpaDirect type == 9" (rd16LE gpaPkt 0 == pktDataUsingGpaDirect)
  check "gpaDirect off8 == 5" (rd16LE gpaPkt 2 == 5)
  check "gpaDirect len8 == 11" (rd16LE gpaPkt 4 == 11)
  check "gpaDirect pfn == 0xabc" (rd64LE gpaPkt 32 == 0xabc)

  -- 5. RNDIS Ethernet wrap/unwrap roundtrip + rejection of short/malformed packets
  let frame := ByteArray.mk ((Array.range 60).map fun i => (i + 1).toUInt8)
  let wrapped := wrapRndisDataPacket frame
  check "rndis wrapped len == 104" (wrapped.size == 104)
  check "rndis unwrap roundtrip" (unwrapRndisDataPacket? wrapped == some frame)
  check "rndis unwrap rejects truncated" (unwrapRndisDataPacket? (wrapped.extract 0 50) == none)
  check "rndis unwrap rejects non-packet" (unwrapRndisDataPacket? (buildRndisInit 1) == none)

  -- 6. Chimney send-buffer completion tracking & free-slot selection
  let mut busy := Array.replicate 4 (0 : UInt64)
  check "chimney initial slot 0" (findFreeTxSlot busy 0 == some 0)
  busy := busy.set! 0 101 |>.set! 1 102 |>.set! 2 103
  check "chimney skips busy slots to 3" (findFreeTxSlot busy 0 == some 3)
  busy := busy.set! 3 104
  check "chimney full returns none" (findFreeTxSlot busy 2 == none)
  busy := markTxComp busy 102
  check "chimney completion frees slot 1" (findFreeTxSlot busy 2 == some 1)
  busy := markTxComp busy 999
  check "chimney unknown tid leaves slot 1 free" (findFreeTxSlot busy 0 == some 1)

  IO.println "vmbus-test: all checks passed"

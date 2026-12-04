import Kernel.Efi

/-! # Pure Lean 4 TPM 2.0 & Azure OpenHCL Attestation Client

Builds and parses TCG TPM 2.0 commands (`NV_ReadPublic`, `NV_Read`, `NV_Write`, `PCR_Read`,
`Quote`) over UEFI `EFI_TCG2_PROTOCOL.SubmitCommand` (`Kernel.Efi.tpmSubmit`) and parses
the Azure OpenHCL composite attestation report stored at NV index `0x01400001`. -/

namespace Kernel.Tpm2

open Kernel

def nvIndexHclReport : UInt32 := 0x01400001
def nvIndexUserData  : UInt32 := 0x01400002
def handleAk         : UInt32 := 0x81000003
def handleOwner      : UInt32 := 0x40000001
def handlePwSession  : UInt32 := 0x40000009

def tagNoSessions : UInt16 := 0x8001
def tagSessions   : UInt16 := 0x8002

def ccNvDefineSpace : UInt32 := 0x0000012a
def ccNvWrite      : UInt32 := 0x00000137
def rcNvDefined    : UInt32 := 0x0000014c
def tpmaNvOwnerRW  : UInt32 := 0x00020002
def ccNvRead       : UInt32 := 0x0000014e
def ccQuote        : UInt32 := 0x00000158
def ccNvReadPublic : UInt32 := 0x00000169
def ccPcrRead      : UInt32 := 0x0000017e
def ccPcrExtend    : UInt32 := 0x00000182

def algSha256 : UInt16 := 0x000b
def algNull   : UInt16 := 0x0010
def algRsassa : UInt16 := 0x0014

@[inline] def rd16BE (b : ByteArray) (i : Nat) : UInt16 :=
  if i + 2 > b.size then 0 else (b[i]!.toUInt16 <<< 8) ||| b[i + 1]!.toUInt16

@[inline] def rd32BE (b : ByteArray) (i : Nat) : UInt32 :=
  if i + 4 > b.size then 0
  else (b[i]!.toUInt32 <<< 24) ||| (b[i + 1]!.toUInt32 <<< 16) ||| (b[i + 2]!.toUInt32 <<< 8) ||| b[i + 3]!.toUInt32

@[inline] def rd32LE (b : ByteArray) (i : Nat) : UInt32 :=
  if i + 4 > b.size then 0
  else b[i]!.toUInt32 ||| (b[i + 1]!.toUInt32 <<< 8) ||| (b[i + 2]!.toUInt32 <<< 16) ||| (b[i + 3]!.toUInt32 <<< 24)

def push16BE (b : ByteArray) (v : UInt16) : ByteArray :=
  b.push (v >>> 8).toUInt8 |>.push v.toUInt8

def push32BE (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push (v >>> 24).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push v.toUInt8

private def pwAuthArea : ByteArray :=
  push32BE (push32BE .empty 9) handlePwSession
    |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0

def pcrSelectionMultiSha256 (pcrs : List Nat) : ByteArray := Id.run do
  let mut b0 : UInt8 := 0
  let mut b1 : UInt8 := 0
  let mut b2 : UInt8 := 0
  for pcrIndex in pcrs do
    if pcrIndex < 8 then b0 := b0 ||| ((1 : UInt8) <<< pcrIndex.toUInt8)
    else if pcrIndex < 16 then b1 := b1 ||| ((1 : UInt8) <<< (pcrIndex - 8).toUInt8)
    else if pcrIndex < 24 then b2 := b2 ||| ((1 : UInt8) <<< (pcrIndex - 16).toUInt8)
  return push16BE (push32BE .empty 1) algSha256
    |>.push 3 |>.push b0 |>.push b1 |>.push b2

private def pcrSelectionSha256 (pcrIndex : Nat) : ByteArray :=
  pcrSelectionMultiSha256 [pcrIndex]

def buildNvReadPublic (nvIndex : UInt32) : ByteArray :=
  push32BE (push32BE (push32BE (push16BE .empty tagNoSessions) 14) ccNvReadPublic) nvIndex

def parseNvReadPublicSize? (rsp : ByteArray) : Option Nat :=
  if rsp.size < 26 || rd32BE rsp 6 != 0 then none
  else
    let authSz := (rd16BE rsp 22).toNat
    let off := 24 + authSz
    if off + 2 > rsp.size then none
    else some (rd16BE rsp off).toNat

def buildNvRead (authHandle nvIndex : UInt32) (size offset : UInt16) : ByteArray :=
  let b := push32BE (push32BE (push16BE .empty tagSessions) 35) ccNvRead
  let b := push32BE (push32BE b authHandle) nvIndex
  let b := b ++ pwAuthArea
  push16BE (push16BE b size) offset

def parseNvReadData? (rsp : ByteArray) : Option ByteArray :=
  if rsp.size < 16 || rd32BE rsp 6 != 0 then none
  else
    let n := (rd16BE rsp 14).toNat
    if 16 + n > rsp.size then none
    else some (rsp.extract 16 (16 + n))

def buildNvDefineSpace (nvIndex : UInt32) (dataSize : UInt16) : ByteArray :=
  let pub := push16BE (push16BE (push32BE (push16BE (push32BE .empty nvIndex) algSha256) tpmaNvOwnerRW) 0) dataSize
  let body := push32BE .empty handleOwner
    ++ pwAuthArea
    ++ push16BE .empty 0
    ++ push16BE .empty pub.size.toUInt16
    ++ pub
  let total := (10 + body.size).toUInt32
  push32BE (push32BE (push16BE .empty tagSessions) total) ccNvDefineSpace ++ body

def buildNvWrite (authHandle nvIndex : UInt32) (data : ByteArray) (offset : UInt16 := 0) : ByteArray :=
  let total := (35 + data.size).toUInt32
  let b := push32BE (push32BE (push16BE .empty tagSessions) total) ccNvWrite
  let b := push32BE (push32BE b authHandle) nvIndex
  let b := b ++ pwAuthArea
  let b := push16BE b data.size.toUInt16 ++ data
  push16BE b offset

def buildPcrReadSha256 (pcrIndex : Nat) : ByteArray :=
  let sel := pcrSelectionSha256 pcrIndex
  let total := (10 + sel.size).toUInt32
  push32BE (push32BE (push16BE .empty tagNoSessions) total) ccPcrRead ++ sel

def parsePcrReadSha256? (rsp : ByteArray) : Option ByteArray :=
  if rsp.size < 30 || rd32BE rsp 6 != 0 then none
  else
    -- 10B hdr + 4B updateCounter + TPML_PCR_SELECTION (4B count + 2B hash + 1B sz + sz bytes)
    let selCount := (rd32BE rsp 14).toNat
    if selCount != 1 || rsp.size < 21 then none
    else
      let szSel := rsp[20]!.toNat
      let digListOff := 21 + szSel
      if digListOff + 6 > rsp.size then none
      else
        let digCount := (rd32BE rsp digListOff).toNat
        let digLen := (rd16BE rsp (digListOff + 4)).toNat
        let dStart := digListOff + 6
        if digCount < 1 || digLen != 32 || dStart + 32 > rsp.size then none
        else some (rsp.extract dStart (dStart + 32))

def buildPcrExtendSha256 (pcrIndex : Nat) (digest32 : ByteArray) : ByteArray :=
  let dig := digest32.extract 0 32
  let body := push32BE .empty pcrIndex.toUInt32
    ++ pwAuthArea
    ++ push32BE .empty 1
    ++ push16BE .empty algSha256
    ++ dig
  let total := (10 + body.size).toUInt32
  push32BE (push32BE (push16BE .empty tagSessions) total) ccPcrExtend ++ body

def buildPcrReadMultiSha256 (pcrs : List Nat) : ByteArray :=
  let sel := pcrSelectionMultiSha256 pcrs
  let total := (10 + sel.size).toUInt32
  push32BE (push32BE (push16BE .empty tagNoSessions) total) ccPcrRead ++ sel

def parsePcrReadMultiSha256? (rsp : ByteArray) : Option (Array ByteArray) := Id.run do
  if rsp.size < 30 || rd32BE rsp 6 != 0 then return none
  let selCount := (rd32BE rsp 14).toNat
  if selCount != 1 || rsp.size < 21 then return none
  let szSel := rsp[20]!.toNat
  let digListOff := 21 + szSel
  if digListOff + 4 > rsp.size then return none
  let digCount := (rd32BE rsp digListOff).toNat
  let mut off := digListOff + 4
  let mut out : Array ByteArray := #[]
  for _ in [0:digCount] do
    if off + 2 > rsp.size then return none
    let digLen := (rd16BE rsp off).toNat
    off := off + 2
    if digLen != 32 || off + digLen > rsp.size then return none
    out := out.push (rsp.extract off (off + 32))
    off := off + 32
  return some out

def buildQuoteMultiSha256 (akHandle : UInt32) (qualifyingData : ByteArray) (pcrs : List Nat) : ByteArray :=
  let sel := pcrSelectionMultiSha256 pcrs
  let body := push32BE .empty akHandle
    ++ pwAuthArea
    ++ push16BE .empty qualifyingData.size.toUInt16
    ++ qualifyingData
    ++ push16BE .empty algNull
    ++ sel
  let total := (10 + body.size).toUInt32
  push32BE (push32BE (push16BE .empty tagSessions) total) ccQuote ++ body

def buildQuoteSha256 (akHandle : UInt32) (qualifyingData : ByteArray) (pcrIndex : Nat) : ByteArray :=
  buildQuoteMultiSha256 akHandle qualifyingData [pcrIndex]

structure QuoteResult where
  quoted : ByteArray
  sigAlg : UInt16
  hashAlg : UInt16
  signature : ByteArray
  deriving BEq

def parseQuoteResponse? (rsp : ByteArray) : Option QuoteResult :=
  if rsp.size < 16 || rd32BE rsp 6 != 0 then none
  else
    let quotedLen := (rd16BE rsp 14).toNat
    let qStart := 16
    let sigOff := qStart + quotedLen
    if sigOff + 6 > rsp.size then none
    else
      let quoted := rsp.extract qStart sigOff
      let sigAlg := rd16BE rsp sigOff
      let hashAlg := rd16BE rsp (sigOff + 2)
      let sigLen := (rd16BE rsp (sigOff + 4)).toNat
      let sStart := sigOff + 6
      if sStart + sigLen > rsp.size then none
      else some { quoted, sigAlg, hashAlg, signature := rsp.extract sStart (sStart + sigLen) }

/-- Parsed Azure OpenHCL composite attestation report (from NV index `0x01400001`). -/
structure HclReport where
  version : UInt32
  reportType : UInt32   -- 2 = AMD SEV-SNP, 4 = Intel TDX
  hwReport : ByteArray  -- 1184 bytes (SEV-SNP) or 1024 bytes (TDX TDREPORT)
  runtimeData : ByteArray
  deriving BEq

def parseHclReport? (blob : ByteArray) : Option HclReport :=
  if blob.size < 1236 then none
  else if blob.extract 0 4 != "HCLA".toUTF8 then none
  else
    let version := rd32LE blob 4
    let reportType := rd32LE blob 1224
    let varDataSize := (rd32LE blob 1232).toNat
    if 1236 + varDataSize > blob.size then none
    else
      let hwLen := if reportType == 4 then 1024 else 1184
      some {
        version
        reportType
        hwReport := blob.extract 32 (32 + hwLen)
        runtimeData := blob.extract 1236 (1236 + varDataSize)
      }

private def hex32 (n : UInt32) : String :=
  let d := Nat.toDigits 16 n.toNat
  String.ofList (List.replicate (8 - d.length) '0' ++ d)

def nvReadPublicSize (nvIndex : UInt32) : IO (Except String Nat) := do
  let rsp ← Efi.tpmSubmit (buildNvReadPublic nvIndex)
  match parseNvReadPublicSize? rsp with
  | some sz => return .ok sz
  | none => return .error s!"TPM2_NV_ReadPublic(0x{hex32 nvIndex}) rc=0x{hex32 (rd32BE rsp 6)}"

/-- Read an entire TPM2 NV index in 1024-byte chunks. -/
def nvRead (nvIndex : UInt32) : IO (Except String ByteArray) := do
  let totalSize ← match ← nvReadPublicSize nvIndex with
    | .ok sz => pure sz
    | .error e => return .error e
  let mut out := ByteArray.empty
  let mut off : Nat := 0
  while off < totalSize do
    let chunk := min 1024 (totalSize - off)
    let mut rsp ← Efi.tpmSubmit (buildNvRead handleOwner nvIndex chunk.toUInt16 off.toUInt16)
    if rd32BE rsp 6 != 0 then
      rsp ← Efi.tpmSubmit (buildNvRead nvIndex nvIndex chunk.toUInt16 off.toUInt16)
    match parseNvReadData? rsp with
    | some part =>
      out := out ++ part
      off := off + part.size
      if part.isEmpty then return .error "TPM2_NV_Read returned empty chunk"
    | none =>
      return .error s!"TPM2_NV_Read(0x{hex32 nvIndex}, off={off}) rc=0x{hex32 (rd32BE rsp 6)}"
  return .ok out

/-- Define a TPM2 NV index under the owner hierarchy if it does not already exist. -/
def nvDefineSpace (nvIndex : UInt32) (dataSize : UInt16) : IO (Except String Unit) := do
  let rsp ← Efi.tpmSubmit (buildNvDefineSpace nvIndex dataSize)
  let rc := if rsp.size >= 10 then rd32BE rsp 6 else 0xffffffff
  if rc == 0 || rc == rcNvDefined then return .ok ()
  else return .error s!"TPM2_NV_DefineSpace(0x{hex32 nvIndex}) rc=0x{hex32 rc}"

/-- Write bytes to a TPM2 NV index (defining it under Owner if missing, e.g. `0x01400002`). -/
def nvWrite (nvIndex : UInt32) (data : ByteArray) : IO (Except String Unit) := do
  if let .error e := ← nvDefineSpace nvIndex data.size.toUInt16 then
    return .error e
  let mut rsp ← Efi.tpmSubmit (buildNvWrite handleOwner nvIndex data 0)
  if rd32BE rsp 6 != 0 then
    rsp ← Efi.tpmSubmit (buildNvWrite nvIndex nvIndex data 0)
  let rc := rd32BE rsp 6
  if rc == 0 then return .ok ()
  else return .error s!"TPM2_NV_Write(0x{hex32 nvIndex}) rc=0x{hex32 rc}"

/-- Extend a SHA-256 PCR digest (32 bytes) under `TPM_RH_NULL` / empty password session. -/
def pcrExtendSha256 (pcrIndex : Nat) (digest32 : ByteArray) : IO (Except String Unit) := do
  if digest32.size != 32 then
    return .error s!"TPM2_PCR_Extend({pcrIndex}) digest must be 32 bytes"
  let rsp ← Efi.tpmSubmit (buildPcrExtendSha256 pcrIndex digest32)
  let rc := if rsp.size >= 10 then rd32BE rsp 6 else 0xffffffff
  if rc == 0 then return .ok ()
  else return .error s!"TPM2_PCR_Extend({pcrIndex}) rc=0x{hex32 rc}"

/-- Read a single SHA-256 PCR digest (32 bytes). -/
def pcrReadSha256 (pcrIndex : Nat) : IO (Except String ByteArray) := do
  let rsp ← Efi.tpmSubmit (buildPcrReadSha256 pcrIndex)
  match parsePcrReadSha256? rsp with
  | some d => return .ok d
  | none => return .error s!"TPM2_PCR_Read({pcrIndex}) rc=0x{hex32 (rd32BE rsp 6)}"

/-- Read multiple SHA-256 PCR digests (up to 8 PCRs in a single selection, returned in ascending PCR order). -/
def pcrReadMultiSha256 (pcrs : List Nat) : IO (Except String (Array ByteArray)) := do
  let rsp ← Efi.tpmSubmit (buildPcrReadMultiSha256 pcrs)
  match parsePcrReadMultiSha256? rsp with
  | some arr =>
    if arr.size != pcrs.length then
      return .error s!"TPM2_PCR_Read(multi) returned {arr.size} != expected {pcrs.length}"
    return .ok arr
  | none => return .error s!"TPM2_PCR_Read(multi) rc=0x{hex32 (rd32BE rsp 6)}"

/-- Produce a signed `TPM2_Quote` over multiple SHA-256 PCRs using `akHandle` (`0x81000003`). -/
def quoteMultiSha256 (akHandle : UInt32) (qualifyingData : ByteArray) (pcrs : List Nat) :
    IO (Except String QuoteResult) := do
  let rsp ← Efi.tpmSubmit (buildQuoteMultiSha256 akHandle qualifyingData pcrs)
  match parseQuoteResponse? rsp with
  | some qr => return .ok qr
  | none => return .error s!"TPM2_Quote(0x{hex32 akHandle}) rc=0x{hex32 (rd32BE rsp 6)}"

/-- Produce a signed `TPM2_Quote` over a single SHA-256 PCR using `akHandle` (`0x81000003`). -/
def quoteSha256 (akHandle : UInt32) (qualifyingData : ByteArray) (pcrIndex : Nat) :
    IO (Except String QuoteResult) :=
  quoteMultiSha256 akHandle qualifyingData [pcrIndex]

end Kernel.Tpm2

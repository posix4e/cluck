import Kernel.Tpm2

open Kernel.Tpm2

private def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"FAIL: {name}")

def main : IO Unit := do
  -- 1. NV_ReadPublic command & response parsing
  let rpCmd := buildNvReadPublic nvIndexHclReport
  check "nvReadPublic len == 14" (rpCmd.size == 14)
  check "nvReadPublic cc == 0x169" (rd32BE rpCmd 6 == ccNvReadPublic)
  check "nvReadPublic idx == 0x01400001" (rd32BE rpCmd 10 == nvIndexHclReport)

  -- Synthetic NV_ReadPublic response with authPolicySize=0, dataSize=2600
  let rpRsp := push16BE .empty tagNoSessions
    ++ push32BE .empty 26
    ++ push32BE .empty 0
    ++ push16BE .empty 14
    ++ push32BE .empty nvIndexHclReport
    ++ push16BE .empty algSha256
    ++ push32BE .empty 0x00020002
    ++ push16BE .empty 0
    ++ push16BE .empty 2600
  check "parseNvReadPublicSize? == 2600" (parseNvReadPublicSize? rpRsp == some 2600)

  -- 2. NV_Read & NV_Write commands
  let rCmd := buildNvRead handleOwner nvIndexHclReport 1024 0
  check "nvRead len == 35" (rCmd.size == 35)
  check "nvRead cc == 0x14e" (rd32BE rCmd 6 == ccNvRead)
  let payload64 := ByteArray.mk (Array.replicate 64 0xab)
  let wCmd := buildNvWrite nvIndexUserData nvIndexUserData payload64 0
  check "nvWrite len == 99" (wCmd.size == 99)
  check "nvWrite cc == 0x137" (rd32BE wCmd 6 == ccNvWrite)

  -- 3. PCR_Read command & response parsing for PCR 4
  let pcrCmd := buildPcrReadSha256 4
  check "pcrRead len == 20" (pcrCmd.size == 20)
  check "pcrRead bitmap PCR4 == 0x10" (pcrCmd[17]! == 0x10)
  let digest32 := ByteArray.mk ((Array.range 32).map fun i => (i * 7 + 3).toUInt8)
  let pcrRsp := push16BE .empty tagNoSessions
    ++ push32BE .empty 62
    ++ push32BE .empty 0
    ++ push32BE .empty 1
    ++ push32BE .empty 1
    ++ push16BE .empty algSha256
    ++ ByteArray.mk #[3, 0x10, 0, 0]
    ++ push32BE .empty 1
    ++ push16BE .empty 32
    ++ digest32
  check "parsePcrReadSha256? roundtrip" (parsePcrReadSha256? pcrRsp == some digest32)

  -- 4. TPM2_Quote command & response parsing
  let qual := ByteArray.mk (Array.replicate 32 0x55)
  let qCmd := buildQuoteSha256 handleAk qual 4
  check "quote len == 73" (qCmd.size == 73)
  check "quote cc == 0x158" (rd32BE qCmd 6 == ccQuote)
  let fakeQuoted := ByteArray.mk #[0xff, 0x54, 0x43, 0x47, 0x80, 0x18]
  let fakeSig := ByteArray.mk (Array.replicate 256 0x99)
  let qRsp := push16BE .empty tagSessions
    ++ push32BE .empty (16 + fakeQuoted.size + 6 + fakeSig.size).toUInt32
    ++ push32BE .empty 0
    ++ push32BE .empty (2 + fakeQuoted.size + 6 + fakeSig.size).toUInt32
    ++ push16BE .empty fakeQuoted.size.toUInt16
    ++ fakeQuoted
    ++ push16BE .empty algRsassa
    ++ push16BE .empty algSha256
    ++ push16BE .empty fakeSig.size.toUInt16
    ++ fakeSig
  match parseQuoteResponse? qRsp with
  | none => check "parseQuoteResponse? succeeded" false
  | some qr =>
    check "quote quoted matches" (qr.quoted == fakeQuoted)
    check "quote sigAlg == RSASSA" (qr.sigAlg == algRsassa)
    check "quote sig matches" (qr.signature == fakeSig)

  -- 5. OpenHCL report parsing (both SNP=2 and TDX=4)
  let rtJson := "{\"keys\":[],\"user-data\":\"00\"}".toUTF8
  let makeHcl (rtype : UInt32) : ByteArray :=
    "HCLA".toUTF8
      ++ ByteArray.mk #[1, 0, 0, 0]
      ++ ByteArray.mk (Array.replicate (32 - 8) 0)
      ++ ByteArray.mk (Array.replicate 1184 0x42)
      ++ ByteArray.mk (Array.replicate 8 0)
      ++ ByteArray.mk #[rtype.toUInt8, 0, 0, 0]
      ++ ByteArray.mk #[1, 0, 0, 0]
      ++ ByteArray.mk #[rtJson.size.toUInt8, 0, 0, 0]
      ++ rtJson
  match parseHclReport? (makeHcl 2) with
  | none => check "parseHclReport SNP" false
  | some r =>
    check "SNP hwReport len == 1184" (r.hwReport.size == 1184)
    check "SNP runtimeData matches" (r.runtimeData == rtJson)
  match parseHclReport? (makeHcl 4) with
  | none => check "parseHclReport TDX" false
  | some r =>
    check "TDX hwReport len == 1024" (r.hwReport.size == 1024)
    check "TDX runtimeData matches" (r.runtimeData == rtJson)
  check "parseHclReport rejects bad magic" (parseHclReport? (ByteArray.mk (Array.replicate 1300 0)) == none)

  let ds := buildNvDefineSpace nvIndexUserData 64
  check "NV_DefineSpace size" (ds.size == 45)
  check "NV_DefineSpace cc" (rd32BE ds 6 == ccNvDefineSpace)
  check "NV_DefineSpace nvIndex" (rd32BE ds 31 == nvIndexUserData)
  check "NV_DefineSpace dataSize" (rd16BE ds 43 == 64)
  -- 6. Multi-PCR read, PCR_Extend, and multi-PCR Quote
  let extCmd := buildPcrExtendSha256 11 digest32
  check "pcrExtend len == 65" (extCmd.size == 65)
  check "pcrExtend cc == 0x182" (rd32BE extCmd 6 == ccPcrExtend)
  check "pcrExtend handle == 11" (rd32BE extCmd 10 == 11)
  check "pcrExtend alg == sha256" (rd16BE extCmd 31 == algSha256)

  let mCmd := buildPcrReadMultiSha256 [0, 1, 2, 4, 7, 11]
  check "pcrReadMulti len == 20" (mCmd.size == 20)
  check "pcrReadMulti b0 == 0x97 (bits 0,1,2,4,7)" (mCmd[17]! == 0x97)
  check "pcrReadMulti b1 == 0x08 (bit 11)" (mCmd[18]! == 0x08)

  let d0 := ByteArray.mk (Array.replicate 32 0x10)
  let d1 := ByteArray.mk (Array.replicate 32 0x11)
  let mRsp := push16BE .empty tagNoSessions
    ++ push32BE .empty (21 + 4 + 4 + 34 + 34).toUInt32
    ++ push32BE .empty 0
    ++ push32BE .empty 1
    ++ push32BE .empty 1
    ++ push16BE .empty algSha256
    ++ ByteArray.mk #[3, 0x03, 0, 0]
    ++ push32BE .empty 2
    ++ push16BE .empty 32 ++ d0
    ++ push16BE .empty 32 ++ d1
  match parsePcrReadMultiSha256? mRsp with
  | none => check "parsePcrReadMultiSha256? roundtrip" false
  | some arr =>
    check "parsePcrReadMultiSha256? count == 2" (arr.size == 2)
    check "parsePcrReadMultiSha256?[0]" (arr[0]! == d0)
    check "parsePcrReadMultiSha256?[1]" (arr[1]! == d1)

  let mqCmd := buildQuoteMultiSha256 handleAk qual [0, 1, 2, 4, 7, 11]
  check "quoteMulti len == 73" (mqCmd.size == 73)
  check "quoteMulti b0 == 0x97" (mqCmd[70]! == 0x97)
  check "quoteMulti b1 == 0x08" (mqCmd[71]! == 0x08)
  IO.println "tpm2-test: all checks passed" 

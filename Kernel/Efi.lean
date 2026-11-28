import Platform

/-! Raw frame and machine operations supplied by the UEFI target. All packet
interpretation happens above this interface. The hosted target reports that
firmware services are unavailable. -/

namespace Kernel.Efi

@[extern "silo_efi_mac"]
opaque mac : IO ByteArray

/-- An empty result means the device currently has no frame ready. -/
@[extern "silo_efi_receive"]
opaque receive : IO ByteArray

@[extern "silo_efi_send"]
opaque send (frame : @& ByteArray) : IO Unit

@[extern "silo_efi_millis"]
opaque millis : IO UInt64

@[extern "silo_efi_idle"]
opaque idle : IO Unit

/-- Exactly 64 bytes of caller-supplied REPORTDATA. The result is a local
TDREPORT, or empty when the platform cannot produce one. -/
@[extern "silo_efi_report"]
opaque report (data : @& ByteArray) : IO ByteArray

/-- The host asked to make a quote of what lies at `address`, `size` bytes of whole pages inside the
memory shared with the claimed device (`Kernel/Hw.lean`), and to put its answer there
(`Kernel/Quote.lean` fills it and reads it). 0 when the host took the request; anything else when it
did not, or when this is no trust domain. Stops the machine if the run is not inside that memory. -/
@[extern "silo_efi_quote_ask"]
opaque quoteAsk (address : UInt64) (size : UInt64) : BaseIO UInt64

/-- Packed confidential VM hardware info from CPUID:
bits 0..7 = Hyper-V isolation type (0=none, 1=VBS, 2=AMD SEV-SNP, 3=Intel TDX),
bit 8 = Hyper-V present, bit 9 = paravisor (OpenHCL) present, bit 10 = native Intel TDX leaf 0x21,
bits 16..23 = shared GPA boundary bit index (vTOM / TDX shared bit). -/
@[extern "silo_efi_cvm_info"]
opaque cvmInfo : IO UInt64

/-- Submit a raw TPM2 command buffer via UEFI `EFI_TCG2_PROTOCOL.SubmitCommand` and return the
raw TPM2 response buffer (starting with the 10-byte TPM2 header). -/
@[extern "silo_efi_tpm_submit"]
opaque tpmSubmit (cmd : @& ByteArray) : IO ByteArray

end Kernel.Efi

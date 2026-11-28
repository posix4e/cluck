/-! # Hyper-V / OpenHCL Hardware Interface

Thin extern bindings to `boot/efi/hv.c` (and hosted stubs in `rt/hosted/efi.c`).
All VMBus, GPADL, NVSP, and RNDIS protocol logic is pure Lean 4 in `Kernel/Vmbus.lean`
and `Kernel/Net/Netvsc.lean`. -/

namespace Kernel.Hv

/-- Detect Hyper-V, map the host-visible shared memory arena (installing it into `Kernel.Hw`),
and initialize SynIC SIMP/SIEFP in polling mode. Returns `true` when ready. -/
@[extern "silo_hv_init"]
opaque init : BaseIO Bool

/-- Post a Hyper-V SynIC message (up to 240 bytes) to `connId` with `msgType` (1 = VMBus).
Returns the 16-bit Hyper-V status code (`0` = `HV_STATUS_SUCCESS`). -/
@[extern "silo_hv_post_message"]
opaque postMessage (connId : UInt32) (msgType : UInt32) (payload : @& ByteArray) : BaseIO UInt32

/-- Poll SynIC SINT2 for the next VMBus control message. Returns empty when no message is waiting. -/
@[extern "silo_hv_poll_message"]
opaque pollMessage : BaseIO ByteArray

/-- Signal a VMBus channel event notification (`HVCALL_SIGNAL_EVENT`) for `connId`. -/
@[extern "silo_hv_signal_event"]
opaque signalEvent (connId : UInt32) : BaseIO Unit

/-- Shared GPA boundary bit (`1 <<< sharedBits`, or `0` when non-isolated). -/
@[extern "silo_hv_shared_boundary"]
opaque sharedBoundary : BaseIO UInt64

/-- Page Frame Number (`addr >>> 12`) for an address inside the Hyper-V shared arena. -/
@[extern "silo_hv_shared_pfn"]
opaque sharedPfn (address : UInt64) : BaseIO UInt64

/-- One-line diagnostic summary of the Hyper-V / OpenHCL initialization state. -/
@[extern "silo_hv_diag"]
opaque diag : BaseIO String

end Kernel.Hv

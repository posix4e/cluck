/-! # What a service is

The one thing an app hands the machine, whichever machine it is: a Nitro Enclave serving its parent over
vsock (`Kernel/Server.lean`) or a trust domain serving TCP (`Kernel/Net/Serve.lean`). It is here by itself
so that neither brings the other's devices into an image. -/

namespace Kernel

/-- What a service is to the machine: `σ` is what it keeps for as long as the machine runs, `κ` what it keeps
for one connection. -/
structure Service (σ κ : Type) where
  /-- What a new connection starts with. -/
  fresh : κ
  /-- Bytes have arrived on a connection. Returns the service's state, the connection's (or `none` to hang
  up on it), and the bytes to send back. -/
  receive : σ → κ → ByteArray → IO (σ × Option κ × ByteArray)

end Kernel

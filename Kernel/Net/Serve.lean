import Kernel.Service
import Kernel.Efi
import Kernel.Net.Tcp
import Kernel.Net.Fragment
import Platform

/-! # A machine in a trust domain that serves

What every service does the same way on the TDX target: take frames from the card, hand them to the network
above it, and hand each TCP connection's bytes to the service as they arrive. It is `Kernel/Server.lean`'s
counterpart for a machine reached over Ethernet, and takes the same `Kernel.Service`: a function from bytes
to bytes that never sees a frame, a segment or an address.

The machine has one address, the one `Internet.Config` gives it, and listens on one port. Datagrams to that
port go to a second function if the service has one. -/

namespace Kernel.Net

/-- What answers a datagram sent to the service's port: the bytes to send back to where it came from, or
nothing. -/
abbrev Datagrams := ByteArray → IO (Option ByteArray)

/-- Everything the machine has while it serves. -/
private structure Served (σ κ : Type) where
  state : σ
  tcp : Tcp.Endpoint
  fragments : Fragment.Cache := {}
  nextIpId : UInt32 := 0
  clients : Array (Tcp.Key × κ) := #[]

private def Served.without {σ κ : Type} (s : Served σ κ) (key : Tcp.Key) : Served σ κ :=
  { s with clients := s.clients.filter (·.1 != key) }

/-- Deals with everything in `events`, including whatever dealing with it stirs up. -/
private partial def settle {σ κ : Type} (cfg : Internet.Config) (now : Nat) (service : Service σ κ)
    (s : Served σ κ) (events : List Tcp.Event) : IO (Served σ κ) := do
  let ev :: rest := events | return s
  match ev with
  | .emit peer segment =>
    if let some frame := Internet.tcpFrame cfg peer segment then Efi.send frame
    settle cfg now service s rest
  | .opened key =>
    settle cfg now service { s with clients := s.clients.push (key, service.fresh) } rest
  | .closed key => settle cfg now service (s.without key) rest
  | .finished key =>
    -- The other end has said all it will; so have we, since every request is answered as it arrives.
    let (tcp, more) := s.tcp.close now key
    settle cfg now service { (s.without key) with tcp } (rest ++ more.toList)
  | .data key bytes =>
    let some (_, connection) := s.clients.find? (·.1 == key) | settle cfg now service s rest
    let (state, connection, reply) ← service.receive s.state connection bytes
    -- An answer longer than the TCP will hold for one connection ends the connection there, with a reset.
    let (tcp, sent) := s.tcp.send now key reply
    let s := { s with state, tcp }
    match connection with
    | some connection =>
      let clients := s.clients.map fun c => if c.1 == key then (key, connection) else c
      settle cfg now service { s with clients } (rest ++ sent.toList)
    | none =>
      -- The service wants no more of this connection; the others carry on.
      let (tcp, more) := s.tcp.close now key
      settle cfg now service { (s.without key) with tcp } (rest ++ sent.toList ++ more.toList)

/-- Four bytes from the platform's random source as one word, for where a new connection's numbering
starts. -/
private def freshWord : IO UInt32 := do
  let b ← Platform.random 4
  return (b.get! 0).toUInt32 <<< 24 ||| (b.get! 1).toUInt32 <<< 16 ||| (b.get! 2).toUInt32 <<< 8 ||| (b.get! 3).toUInt32

private def input {σ κ : Type} (cfg : Internet.Config) (now : Nat) (port : UInt16) (service : Service σ κ)
    (datagrams : Option Datagrams) (s : Served σ κ) (frame : ByteArray) : IO (Served σ κ) := do
  let (fragments, event) := s.fragments.receive now cfg frame
  let s := { s with fragments }
  match event with
  | some (.transmit answer) => Efi.send answer
  | some (.fragmentReply peer proto body) =>
    for answer in Fragment.ipFrames cfg peer proto body s.nextIpId do Efi.send answer
    return { s with nextIpId := s.nextIpId + 1 }
  | some (.udp peer src dst bytes) =>
    if dst == port then
      let some answer := datagrams | return s
      let some bytes ← answer bytes | return s
      if let some frame := Internet.udpFrame cfg peer dst src bytes then Efi.send frame
      else
        for frame in Fragment.udpFrames cfg peer dst src bytes s.nextIpId do Efi.send frame
        return { s with nextIpId := s.nextIpId + 1 }
  | some (.tcp peer segment) =>
    -- Only a new SYN needs an initial sequence number. Dropped traffic and
    -- bulk data must not consume hardware entropy.
    let iss ← if segment.size ≥ 20 && segment[13]! &&& 0x12 == 2 then do
      try pure (some (← freshWord))
      catch _ => pure none
    else pure (some 0)
    let some iss := iss | return s
    let (tcp, events) := s.tcp.receive now iss peer segment
    return ← settle cfg now service { s with tcp } events.toList
  | _ => pure ()
  return s

private partial def loop {σ κ : Type} (cfg : Internet.Config) (port : UInt16) (service : Service σ κ)
    (datagrams : Option Datagrams) (s : Served σ κ) (lastTick : Nat) : IO UInt32 := do
  let now := (← Efi.millis).toNat
  let frame ← Efi.receive
  let s ← if frame.isEmpty then pure s else input cfg now port service datagrams s frame
  let (s, lastTick) ← if now ≥ lastTick + 20 then do
    let (tcp, events) := s.tcp.tick now
    pure (← settle cfg now service { s with tcp, fragments := s.fragments.expire now } events.toList, now)
  else pure (s, lastTick)
  if frame.isEmpty then Efi.idle
  loop cfg port service datagrams s lastTick

/-- Brings the network up and serves `service` on TCP port `port` for as long as the machine runs. `state`
is what the service starts with. With `datagrams`, UDP to the same port is answered too. Returns only if
the machine has no card to serve on, with the status to stop with. -/
def serve {σ κ : Type} (port : UInt16) (service : Service σ κ) (state : σ)
    (datagrams : Option Datagrams := none) : IO UInt32 := do
  let mac ← Efi.mac
  if mac.size != 6 then return 2
  let cfg : Internet.Config := { mac }
  -- Announce the static IPv4 address at link-up (RFC 5227). Routers can
  -- deliver an inbound connection immediately, before the first ARP lookup.
  if let some announcement := Internet.solicit cfg cfg.ipv4 then Efi.send announcement
  let what := if datagrams.isSome then "TCP and UDP" else "TCP"
  Platform.write s!"silo: Ethernet ready, serving {what} {port}\n".toUTF8
  loop cfg port service datagrams { state, tcp := { listenPort := port } } 0

end Kernel.Net

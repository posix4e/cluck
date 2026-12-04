# Threat model

What cluck defends, from whom, and where it does not. It is one page on purpose: this says what the model
is, and the code and its comments say how each piece is done. An app adds its own to it; the block builder
in `evm/` is the example at the end.

Each defence is marked **Built**, **Partly** or **Not built**. Built means it is in the source and
something named here checks it. It does not mean proved unless it says so. A defence that is not built is
not a defence yet.

## The setting

One program, measured before it starts, runs alone in a confidential virtual machine. There are three kinds
of party:

- **Under it, and has to be honest:** whoever makes the isolation and signs the evidence.
- **In it, and has to be correct:** the image. All of it runs in one address space at the processor's
  highest privilege, so a flaw in any part of it is a flaw in all of it.
- **Around it, and assumed hostile:** whoever runs the machine it is a guest of, the network, and every
  peer it talks to.

| | Intel TDX | AWS Nitro Enclaves |
|---|---|---|
| Hostile | the host, every device it shows the guest, the network | the parent instance |
| Under it | Intel: the processor, the TDX module, the quoting enclave. The firmware (below) | AWS: the hypervisor, the Secure Module, the processor |
| Bytes come in by | a network card's queues, in memory the host reads and writes; every device register, which the host answers | one vsock device, emulated by the hypervisor |
| A device that lies | is the attacker | is a fault in something trusted |
| Page tables and exceptions | the firmware's | the image's own |
| Random bytes | the processor's `RDRAND` | the Secure Module |
| Evidence | a quote: the firmware's measurement and the image's | a signed document: three measurements of the image |

The two targets share the runtime, the proofs, and everything in Lean above the drivers.

## What is protected

1. **The image does what its source says and nothing else.** Evidence says "this measured image is
   running". That is worth only as much as it is true that bytes from outside cannot make the image do
   what its source does not.
2. **What an app keeps in memory is the app's:** keys, counters, other people's data.
3. **Evidence means what a relying party takes it to mean:** it comes from this image, it is about this
   answer, and it is not a recording.

## What the attacker can do

Assume root on the host, or on the parent instance. They:

- choose every byte the guest receives, in what pieces and order they like, and when;
- drop, repeat and reorder anything, and open and abandon connections at will;
- start, stop and restart the guest, and run as many copies as they please;
- on TDX, answer every device register as they like and change shared memory while the guest reads it;
- share the processor and its caches with the guest, and time every answer;
- read the console.

Anyone further away reaches the guest only through them.

## What is trusted

This list and nothing else.

- **The chip vendor**, as in the table. Nothing here defends against Intel on TDX or AWS on Nitro.
- **On TDX, the firmware.** It starts the image and never leaves: it owns the page tables and the
  exception handlers and shares the address space, so it could read anything. It is measured. On a machine
  of your own it is built from source ([TDX.md](TDX.md)); on Google Cloud it is Google's, and nobody else
  can build it.
- **The toolchain:** the Lean compiler, the C compiler and linker Lean ships, and Lean's own `Init` and
  `Std`, linked in as released and not reviewed here.
- **This repository.** Lean for everything that reads a byte from outside. Under it a runtime that is part
  Lean, part small programs printed as C, and part C written by hand. [README.md](README.md) says how much
  of each; [TODO.md](TODO.md) says what is proved and what is only tested.
- **The verifier, and how it learns what to expect.** `verify/` decides, off the host, whether evidence is
  to be believed, so it is as trusted as the image. The measurements it compares against come from this
  repository and its CI.

## The rules, and what they stop

Seven rules carry the design. [CONTRIBUTING.md](CONTRIBUTING.md) holds every change to them.

1. **Outside bytes are parsed in Lean,** which checks every index. C and assembly interpret none of them.
2. **One flaw is not enough.** Nothing the host runs is in the guest: no Linux, no C library, no parser or
   cryptography of someone else's. A flaw that breaks the host then does not also break the guest. A new
   dependency in the image has to make its case against this rule.
3. **What a device says is a number to check:** read once, cut to what it can be, not read again.
4. **A state its authors called impossible stops the machine.** Nothing carries on, and nothing falls back
   to a weaker way.
5. **Nothing outlives the machine.** No state is kept outside memory and nothing is sealed to a disk.
6. **A secret never decides** a branch, an address, or how long something takes.
7. **The image is the same file every time it is built from source,** and it is measured.

| Attack | What stands in the way | Status | What is left |
|---|---|---|---|
| Bytes that corrupt memory through a parser | Rule 1. The vsock protocol is fuzzed (`VsockTest.lean`) and its table proved bounded for every sequence of packets (`Kernel.Vsock.bounded_always`) | Built | The network stack on TDX is tested, not proved |
| The same through the runtime under Lean | Held to Lean's own runtime by differential tests, under AddressSanitizer and UBSan in CI. The allocator is proved for small blocks (`Mini/AllocProofs.lean`) | Partly | The C written by hand is tested only. The printer to C and the C compiler are trusted to keep the meaning |
| Turning a memory bug into the attacker's code | On Nitro: code cannot be written, data cannot be run, and there is a hole under the stack (`scripts/check-protection`, and in a real enclave `scripts/enclave-checks`) | Partly | On TDX the page tables are the firmware's; only the builder's images add the hole (`boot/efi/guard.c`). Reusing code already there is not addressed on either |
| A device that lies | Rule 3. The C under a driver reaches only the device's registers and one arena, by copy (`Kernel/Hw.lean`). Nitro's two drivers are run against a device that lies (`DriverTest.lean`) | Partly | The two network drivers on TDX keep rule 3 and have never been run against a card that misbehaves on purpose |
| Exhausting the guest | Rule 4. Tables, buffers and every wait on a device are bounded, and running out is a refusal or a stop | Built | The host can always stop the guest. An app loses its keys with the machine and has to be designed for that |
| Rollback, and running many copies | Rule 5: there is nothing to roll back | Built | An app that must count something for its whole life has to make its life the machine's: a key made at boot, and counters beside it |
| Timing, caches and speculation | Rule 6. Freed memory is zeroed. `Secret.equal` and `Secret.select` are checked to let no secret decide a branch, loop, address or division (`Mini/Constant.lean`). Where the runtime reads at an index it has just checked, the index is masked first, and the mask is proved (`Mini/WordProofs.lean`). On Nitro the processor's data-independent timing mode is turned on where offered | Partly | That mode is not turned on on TDX. Nothing has been measured on a running machine. Lean's `Nat`, and `==` on strings and bytes, are not such code. The bounds checks compiled Lean makes itself are not masked |
| A different image from the one reviewed | Rule 7. CI builds the Nitro image twice from nothing and compares every byte. The verifiers accept evidence only with the expected measurements and refuse a guest started in debug mode (`verify/verify-attestation`, `verify/verify-tdx-quote`) | Partly | Google's firmware is measured, but only Google can say what it is. The expected measurements reach a relying party by way of this repository |
| Evidence replayed, or borrowed | Evidence carries bytes the asker chose, and a verifier accepts only its own | Built | Evidence says nothing of the connection it came over unless the app puts a key of its own in it (`Kernel/Evidence.lean`). On TDX anyone who reaches the port can have a quote made, as often as they ask |
| Weak randomness | Random bytes come from the source in the table, and a source that fails is a refusal: nothing falls back | Built | Nothing here judges how good the bytes are |

## Not defended

- **Reuse of the code that is there.** Everything is at fixed addresses in one address space. The defence
  against a memory-safety bug being steered through existing code is not having the bug.
- **Speculative reads in compiled Lean, and power and frequency channels.**
- **The toolchain.** A build that repeats says nothing about the compiler that made it.
- **Time.** The guest has a counter and no clock it can trust for the date.
- **How a relying party learns the right measurements,** other than from this repository.
- **The network.** On TDX the OS gives an app TCP, and nothing that says who is at the other end. No secret
  should pass on the strength of a connection.

## Not goals

- Keeping an app available against its own host.
- Protecting the host.
- Protecting anything from the chip vendor.

## Example: the Ethereum builder

`evm/` builds Ethereum blocks in a TDX guest and bids with them through relays. What it adds to the above:

- **Parties.** A *sender* seals a transaction to a key that exists only in the guest, and can check a
  quote for that key first. The *door*, on another machine, hands sealed transactions in; it sees who sends,
  when, and how long the message is. The *feeder*, the operator's machine, proposes every other
  transaction, names the block built on, the slot, the fee recipient and the date, and asks for every
  block. *Relays* are sent each whole block. All four are outside the guest, and none is trusted.
- **Trusted besides.** Four certificate roots built into the image, for the relays' names, and mathlib's
  prebuilt modules, which the image is linked against.
- **Kept in memory.** The key that signs bids, the key sealed transactions are opened with, and sealed
  transactions until their last slot. The keys are made from `RDRAND` at start, are never written
  anywhere, and are gone when the machine stops.

**What a sender is promised** is what a private endpoint such as Flashbots Protect promises, with less
inside the TEE behind it. Each of these is Built:

- A sealed transaction is not in the public mempool. It leaves the guest only inside a block sent to
  relays.
- It is tried first in a block, before anything the feeder proposed, whatever order the feeder asks for
  (`Build.inOrder`). Nothing of the feeder's choosing runs before it in that block.
- It is left out if what it runs would fail, and then pays nothing (`Fast.Allowance.mustSucceed`).
- It is not built for a slot after the last its sender named.
- Neither the cloud nor the operator is shown its bytes or its signature: they are in nothing the guest
  hands back, and leave it only inside TLS to a relay. No request returns a key, or has anything signed
  but a bid for a block the guest has just built.

**What a sender is not promised:**

- **That the operator will not trade against it.** As with any builder, that is trusted. The feeder cannot
  read a sealed transaction, but it chooses what runs after it, and relays publish each bid's gas, value
  and count. So it can work out what a trade did and act on that in a later block. This is reasoned, and
  has not been tried.
- **Privacy of what it touches, unless it brings its own proofs.** Otherwise the guest has to ask the
  feeder to prove the accounts and storage it reads.
- **Privacy from relays.** They read every block before a proposer signs for it.
- **That it gets in.** The door and the feeder can drop it, hold it back, or leave its state unproven.
- **The right chain, slot or date.** The guest takes all three on the feeder's word. A block on the wrong
  head, or a bid for the wrong slot, is a relay's to refuse. Relays' certificates are judged at the
  feeder's date, and revocation is not checked.
- **Refunds.**
- **Anything, after a memory-safety flaw.** The keys share an address space with every parser.
- **Measured timing.** The code that uses the keys is written so that no secret decides its time, and is
  checked by reading (`evm/scripts/check-secret-code`), not by measurement.

[REPORT.md](REPORT.md), under "What a relying party trusts", has the long form, and says which image is
running. Whether the running image has what this page calls Built is in [TODO.md](TODO.md).

## Keeping this page short

This page changes when the model does: something new to protect, a new party, a new way in for bytes,
something newly trusted, or a row's status. What one function or driver exposes goes in the comment at the
top of its file. What was run, and when, goes in [TODO.md](TODO.md). There are no dates here and no history.

The long version this replaced is
[THREAT_MODEL.md at 54fffa1](https://github.com/posix4e/cluck/blob/54fffa1a0c5495dd11eb9cd72d6172de03e84e8f/THREAT_MODEL.md).

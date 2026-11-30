# hello: the smallest app on silo-os

A machine that greets whoever sends it a name. It is here to be copied: a package of its own beside
the OS, as an app of yours would be, with everything the app is in one file.

- `Main.lean`: the app, about forty lines. A `Kernel.Service` (what it keeps, what it keeps for one
  connection, what it answers) and a `main` that hands it to `Kernel.Net.serve`.
- `lakefile.lean`: the package. It requires the OS and names the program.
- `test`: boots the image and greets it.

The card, the addresses, the TCP and the loop that drives them are the OS's
(`Kernel/Net/Serve.lean`). The app is a function from bytes to bytes and never sees them.

## Build it and talk to it

From this directory, with QEMU and OVMF installed; Lean is pinned by `lean-toolchain`:

```
../../scripts/build-efi dev hello        # .lake/build/efi/dev/hello/BOOTX64.EFI, about 440 KB
../../scripts/run-efi dev hello          # the machine, under QEMU's emulated processor
```

and from a second terminal:

```
$ echo world | nc -N 127.0.0.1 5005
hello, world. That makes 1.
```

`./test` does that and more by itself: two connections at once, a name sent in two pieces, and a
line longer than the app will hold.

In a trust domain, on an Intel TDX host with the firmware [TDX.md](../../TDX.md) describes:

```
export SILO_TDVF=/path/to/OVMF.fd
../../scripts/build-efi tdx hello && ./test tdx
```

The `tdx` image refuses to start anywhere but in a trust domain.

## On Google Cloud

The same `tdx` image serves as a trust domain on Compute Engine, where the OS drives Google's network
card itself. It needs `gcloud` signed in with a project set, a storage bucket, a subnet 10.0.2.0/24
(the machine's address is fixed at 10.0.2.15), and a firewall rule that lets you reach TCP 5005 on
machines with the tag; `../../scripts/gce-try` says at its top how it makes one for you. The machine
costs money while it is up, about 23 cents an hour when this was written:

```
SILO_GCE_BUCKET=BUCKET SILO_GCE_TAGS=TAG \
  SILO_GCE_NET=nic-type=GVNIC,subnet=SUBNET,private-network-ip=10.0.2.15 \
  ../../scripts/gce-try hello .lake/build/efi/tdx/hello/BOOTX64.EFI     # prints its public address and its console
./test at ADDRESS
../../scripts/gce-try --end hello                                        # the machine, its image and its disk, deleted
```

Google's firmware is under the image there and stays: it is trusted, and what a quote from such a
machine says of the image is in the builder's report ([REPORT.md](../../REPORT.md)).

## Make it yours

Copy this directory anywhere, and in `lakefile.lean` take the OS from git, pinned to a commit, since
what is pinned is part of what the image measures:

```
require «silo-os» from git "https://github.com/posix4e/cluck" @ "<the commit's hash, all 40 characters>"
```

The OS's scripts are then under `.lake/packages/silo-os/scripts/` (`test` names the one it runs).
Change `Main.lean`: the service's
two types and its `receive` are the whole of what there is to write.

## What this does not have

- **An attestation.** The app answers greetings and nothing ties an answer to the machine. One that
  should calls `Kernel.Efi.report` with 64 bytes of its choosing, as the demo does
  (`perform` in `TdxMain.lean`), and its asker has the report quoted. On Google Cloud nobody outside
  can do that, and the guest asks for the quote itself (`Kernel/Quote.lean`), as the builder does.
- **TLS**, files, threads, or a second connection out. The app is one loop on one processor.

What the OS under it defends against, and what it does not, is in
[THREAT_MODEL.md](../../THREAT_MODEL.md).

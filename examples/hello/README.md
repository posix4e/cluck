# hello: the smallest app on silo-os

A machine that greets whoever sends it a name, and that can show which program did the greeting. It
is here to be copied: a package of its own beside the OS, as an app of yours would be, with everything
the app is in one file.

- `Main.lean`: the app, about sixty lines. A `Kernel.Service` (what it keeps, what it keeps for one
  connection, what it answers) and a `main` that hands it to `Kernel.Net.serve`.
- `lakefile.lean`: the package. It requires the OS and names the program.
- `test`: boots the image, greets it and asks it for evidence.

The card, the addresses, the TCP and the loop that drives them are the OS's
(`Kernel/Net/Serve.lean`). The app is a function from bytes to bytes and never sees them.

## Build it and talk to it

From this directory, with QEMU and OVMF installed; Lean is pinned by `lean-toolchain`:

```
../../scripts/build-efi dev hello        # .lake/build/efi/dev/hello/BOOTX64.EFI, about 700 KB
../../scripts/run-efi dev hello          # the machine, under QEMU's emulated processor
```

and from a second terminal:

```
$ echo world | nc -N 127.0.0.1 5005
hello, world. That makes 1.
```

`./test` does that and more by itself: two connections at once, a name sent in two pieces, a line
longer than the app will hold, and a request for evidence, which under an emulator the machine must
answer by saying it has none.

In a trust domain, on an Intel TDX host with the firmware [TDX.md](../../TDX.md) describes:

```
export SILO_TDVF=/path/to/OVMF.fd
../../scripts/build-efi tdx hello && ./test tdx
```

The `tdx` image refuses to start anywhere but in a trust domain.

## Which program greeted you

A line `attest` and a word of your own is answered, in a trust domain, with evidence:

```
$ echo "attest $(head -c 16 /dev/urandom | xxd -p)" | nc -N ADDRESS 5005
quote 040002008100000000000000939a7233f79c4ca9…
```

The evidence is of 64 bytes the app chose (`said` in `Main.lean`): your word, cut or filled with zeros
to 32 bytes, and the count of names greeted so far, as 32 bytes. The trust domain puts them in a
report beside the measurements of the firmware and of the image that was started, and the host is
asked to have the report made a quote, which Intel's key vouches for and anyone can check anywhere.
The answer is one line:

- `quote` and the quote in hexadecimal, where the host makes one: on Google Cloud, and under QEMU
  when it was started with a quoting service to go to (`SILO_TDX_QGS=/var/run/tdx-qgs/qgs.socket`
  with Intel's service on the host);
- `report` and the 1,024 bytes of the report, where the host would not: whoever runs that host can
  have it quoted;
- `no evidence:` and why, outside a trust domain.

`./test tdx` requires one of the first two and checks that it is of the word it sent and the count
it was told. A quote says that a machine with the measurements in it chose those 64 bytes after you
chose your word. It does not say the connection you asked over ends at that machine: the app has no
key, and anyone on the way can carry your asking there and the answer back. An app that needs that
puts a key of its own in what it has quoted, as the builder does.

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
./test at ADDRESS hello.quote                                            # greets it, and keeps the quote it gives
../../scripts/gce-check .lake/build/efi/tdx/hello/BOOTX64.EFI hello.quote
../../scripts/gce-try --end hello                                        # the machine, its image and its disk, deleted
```

`gce-check` answers four questions about the quote, and needs `node`, `openssl` and the network: is
it a real quote, signed up to Intel's root; does Intel stand by the platform today; is it a quote of
this file, by working out from the file what the machine measured when it started it; and is the
firmware one Google signed for. Anyone can ask them of a machine they did not start, given the image's
file, which builds to the same bytes from the same commit. Google's firmware is under the image there
and stays: it is trusted, and what a quote from such a machine does and does not say is in the
builder's report ([REPORT.md](../../REPORT.md)).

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

- **A key.** The evidence ties a count to a program and not a connection to a machine, as said
  above, and a greeting by itself comes with no evidence at all.
- **A limit on asking.** Each `attest` has the host make a quote, and the machine does nothing else
  while it waits: some 40 ms on Google Cloud, up to five seconds with a host that is slow. Whoever
  can reach the port can keep it busy that way.
- **TLS**, files, threads, or a second connection out. The app is one loop on one processor.

What the OS under it defends against, and what it does not, is in
[THREAT_MODEL.md](../../THREAT_MODEL.md).

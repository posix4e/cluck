# To do

What is done and what is left, in the order it has to happen. "Done" means it runs and something checks it;
where that something is only an emulator, the line says so.

Entries here that send the reader to `THREAT_MODEL.md` for the detail of something were written when that
file was a long dated record. It is one page now, and the record is kept
[as it last stood](https://github.com/posix4e/cluck/blob/54fffa1a0c5495dd11eb9cd72d6172de03e84e8f/THREAT_MODEL.md).

## Intel TDX Ethernet guest

On 2026-11-18 the TDX EFI image booted on Intel hardware under Linux
7.0.0-14-generic and QEMU 10.2.1 with the two TDVF patches in `boot/efi/`.
The development EFI profile ran under QEMU TCG on an Arm Mac. The hardware
image refused to start in ordinary emulation.

- **One loop for any service, and the smallest app on it** (2026-11-29). What the demo did for itself
  on this target (frames from the card, the network, each TCP connection's bytes to the service) is now
  `Kernel/Net/Serve.lean`, and takes the same `Kernel.Service` the Nitro target's loop does
  (`Kernel/Service.lean`, moved out of `Kernel/Server.lean` so that neither target brings the other's
  devices into an image). `TdxMain.lean` is the demo on it, and `examples/hello/` is a forty-line app in
  a package of its own with a test, to be copied. `scripts/run-efi` now looks for an image under the
  directory it is run from before the OS's.
  - Run: the demo's two tests (`scripts/test-efi`, `scripts/test-efi-ipv6`) and the app's (`./test`),
    each under the emulator and in a trust domain on the machine here, and the OS's process tests. All
    passed.
    The app was also copied out of the repository, with the OS taken from git at a pinned commit as its
    README says: it built and passed its test under the emulator, and its image was the same bytes as
    the one built beside the OS (`42a7e3df…5437655f`, the development profile).
  - Not run: the Nitro image, which the move of `Service` touches only by an import; `evm/`, which
    uses none of this.
  - **The loop drives the card itself, and the app serves on Compute Engine** (2026-11-30). At first
    the loop took frames through firmware, as the demo had, and so could not serve where firmware has
    no driver for the card. It now takes the card when it is one of the two `Kernel/Net/Wire.lean`
    drives, as the builder's machine does, asks Google's card once a second whether it has started
    over, and keeps the firmware's driver for a machine with neither card. The demo's image changes
    with it: under QEMU its frames now come through `Kernel/Net/VirtioNet.lean` (THREAT_MODEL.md).
    - Run again on it: the demo's two tests and the app's, each under the emulator and in a trust
      domain here. All passed.
    - On Compute Engine: the app's TDX image (`2d3ee02f…3d54ee4f`, 1.4 MB; first written here
      as 436 KB, a misreading of 1,435,648 bytes that the front page and the app's README repeated
      until they were corrected the same day) as a trust domain
      (`c3-standard-4`, us-central1-a, Google's firmware, 00:42 to 00:45 UTC). Its console: "the
      network card is driven from here: Google's card, packets of 1460: the newer way", then serving.
      From the machine here over the Internet the app's whole test passed (`./test at ADDRESS`: a
      greeting, two connections at once, a name in two pieces, a line too long), and `nc` got its
      greeting. The machine, its image and its disk file were deleted. About three minutes at 23
      cents an hour.
    - Not run there: the demo's image, anything over IPv6, a quote. Not run anywhere on the new loop:
      a card that starts over while serving.
  - **The app shows which program it is** (2026-11-30). `Kernel/Evidence.lean`: a service hands in 64
    bytes and gets a quote of a report of them where the host makes one, the report where it will
    not, and a reason outside a trust domain; it is `Kernel/Quote.lean`, which the builder already
    asks through, with the report made here. `examples/hello` answers a line `attest` and a word
    with evidence of that word and its count of greetings, and its test asks for it.
    - Under the emulator: "no evidence: this machine is not a trust domain", as the test requires.
    - In a trust domain here: a report without a quoting service given to QEMU; with one
      (`SILO_TDX_QGS`), a quote of 5,243 bytes whose signatures `evm/demo/check-quote.mjs` followed
      to Intel's root, carrying the test's word and the count 5. Its measurements were not
      compared with anything: nothing here works out what this firmware measures of an image.
    - On Compute Engine (`c3-standard-4`, us-central1-a, 07:14 to 07:19 UTC): the TDX image
      (`ca2e0f75…cb11ce79`, 1,449,984 bytes) gave a quote of 8,000 bytes to the test run from the
      machine here over the Internet, of the test's word and the count 5, and `scripts/gce-check`
      held on all four of its questions: a real quote, Intel standing by the platform that day,
      RTMR1 the one worked out from the image's file, the firmware one Google signed for. The
      machine, its image and its disk file were deleted. About five minutes at 23 cents an hour.
    - Not run: a host that takes the request and never finishes it; many askings at once; the
      quote checked by anyone but the author, from a build of their own.
    - The image is 1.4 MB for sixty lines of app because all of Lean's `Init` comes with it, the
      initializers of its tactics and syntax among them (the link map shows them). The next item
      is what was done about that.
  - **EFI images start Lean's library for running only** (2026-11-30). A program written the older
    way calls `initialize_M` for the library's modules, which builds what the compiler uses as well
    as what a running program can. `scripts/runtime-start` has the linker send those calls to
    `runtime_initialize_M`, which is what Lean's compiler has a program written the newer way call
    (`emitMainFn`, Lean/Compiler/LCNF/EmitC.lean in 4.35.0), and both `scripts/build-efi` and
    `evm/scripts/build-efi` now link that way, after linking whole once for the check: no constant
    in the image may lack the `_init_` function that builds it. THREAT_MODEL.md says what that
    assumes and what the check cannot see.
    - Sizes, before and after, same sources: the app 1,449,984 to 714,240 bytes (TDX); the demo
      1,525,760 to 790,016; the builder's twin for the test relay 4,160,512 to 3,194,880 (the
      objects the running guest's image was linked from, linked both ways, gave the same two
      sizes); the stack test's image 1,081,344 to 345,600. The check found nothing in any of them.
    - Run on images built this way: the app's test under the emulator and in a trust domain here
      (a quote, with the quoting service); the demo's two tests, each both ways; the builder's
      stack test under the emulator. The app's image (`b6095ba0…066e1c3f`) built to the same
      bytes twice, and on Compute Engine (08:51 to 08:56 UTC) passed its test over the Internet
      and gave a quote on which `scripts/gce-check` held in all four questions; machine, image
      and disk file deleted.
    - The builder: the twin (`3f02c72d…`, built in a second checkout whose dependencies were
      copied from the first, nothing downloaded) ran 40 slots in a trust domain here against
      the test relay on this machine and nothing else (`/data/eth/shadow/start40`, 08:42 to
      08:50 UTC): a bid in 39 slots, the first being the run's own start; 2,664 blocks built,
      1,659 sent, every one judged valid by the node here; 1,659 answers of 200. Rounds a slot
      were 64 at the median against 29 and 50 in the two earlier runs of the same length; the
      chain's load differs by the hour and nothing is claimed of speed.
    - The same day, the same for the Nitro image (`scripts/build-bare`) and the test processes
      (`scripts/build-min` here and in `evm/`), so that what answers a test is started the way
      an image is; on macOS, whose linker has no such option, a test process still starts the
      library whole. The enclave's kernel image went from 1,320,480 to 589,456 bytes and the
      self-test's from 1,197,872 to 470,944. Run here: the self-test and the big-number test as
      processes on the minimal runtime, the same output as on Lean's own; the demo's service
      test against the process linked this way; the self-test's image on an emulated machine in
      two of its shapes, the same output again; the builder's service linked this way answered
      the eight kept fixtures as kept. The rest of what CI's `bare` job does was left to CI.
    - Not run: the Nitro image in a real enclave since this (nor since several earlier
      changes; that needs AWS and the owner's word); the builder's own image for real relays
      built this way, on Compute Engine or anywhere. The image running there is the one of
      2026-11-26 and stays until a new one is wanted, when it would be 3.2 MB and not 4.2.
      REPORT.md and the builder's page speak of the image that runs, and are unchanged.
  - Not done: the app has no attestation of its answers; the demo shows how.
- IPv4 hardware tests exercised concurrent TCP streams, the maximum 65,536-byte
  demo payload, random data, the reference self-test digest, half-close, rejection of
  invalid frame lengths, UDP echo and an 8,032-byte fragmented UDP datagram.
- An independent peer exercised IPv6 neighbor discovery, ICMPv6 echo, UDP and the
  framed TCP service over a QEMU point-to-point Ethernet link on real TDX.
- The DNS probe used the guest's resolver to obtain both A records for
  `ipv4only.arpa.` through QEMU on hardware. Native tests also exercised AAAA
  lookup, TCP retransmission, reassembly and the static next-hop cache.
- Intel QGS produced a 5,243-byte quote. Intel DCAP returned success with current
  collateral, matching verifier REPORTDATA and DEBUG clear. A fresh boot's quote
  matched the first boot's MRTD and all four RTMRs. The supplied verifier rejected
  a stale challenge and a mismatched RTMR1 policy. Verification in this test ran
  on the host. Application-level authentication and a deployment's own
  off-host measurement policy remain separate work.

| Tested binary | SHA-256 |
|---|---|
| TDX BOOTX64.EFI | `ddac15b56d362d845d3d029ad5a63b667cfe02538967fce5ca6d4782001b8159` |
| Patched combined TDVF | `1598169e86de5fe7feaf30ca5243d0fa9434396e82a7d672d905a7cded94ec83` |

The EFI image was rebuilt twice with the pinned Lean toolchain and produced the
same SHA-256 on the build machine. The network uses static addresses. DHCP, SLAAC,
TLS and a POSIX sockets interface are outside this implementation. Build and run
instructions are in [TDX.md](TDX.md).

**A fault in closing, found on 2026-11-22** in a capture of the builder's guest
(`evm/`): a segment that lay wholly behind what had been received was answered
and dropped, its acknowledgement with it. QEMU's TCP, like BSD's, acknowledges
bytes that reach it after its FIN by sending the FIN again, so the last bytes of
every connection the guest opened waited a second for their retransmission, and
the connection stayed in the table that long. `Kernel/Net/Tcp.lean` now takes the
acknowledgement of such a segment; `net-tcp-test` has the case, which fails
without the change. The image with it is `9dbd42e7…d731193c`: in 142
connections of a run on it the guest's FIN came 1.9 ms after the peer's at the
median, where in 214 before it had been 1,017 ms.

**A trial of a fast TCP** (`Kernel/Net/Flat.lean`, 2026-11-22), to find out how
many short connections a second a TCP written in Lean can take. In no image.
Frames come and go in batches; nothing is allocated for a frame; a connection is
64 bytes in one flat table found by a keyed hash (SipHash-2-4); a SYN is answered
from a cookie and nothing kept until the handshake's third packet; time is a
sweep over the table; what can be tuned is one record, `Tuning`.

- What it does: the handshake by cookie, with the peer's largest segment kept in
  the cookie; data in, in order; an answer of any length out, cut to the peer's
  largest segment and kept inside the peer's window and one of its own that opens
  with acknowledgements and shuts to a segment when a timer fires; sending again
  on a timer, the wait doubled each time, and a reset after so many; both orders
  of closing; a reset for a segment that belongs to nothing.
- **Speed**, by `net-flat-bench`: clients made up in memory open a connection,
  send 100 bytes, take 128 back and close, four frames in and three out, and only
  time inside the stack (timers included) is counted. On one core of this machine
  (a Xeon with 64, the others busy with the builder's run):

  | open at once | checksums made and checked | left to the card |
  |---|---|---|
  | 1,000 | 1.28 million connections a second | 2.01 million |
  | 1,000,000 | 0.85 million | 1.03 million |

  (Before timers and windows were in it, 1.0 and 1.6 million with a million
  open; the difference has not been looked into.)

  On more than one core, as so many copies that share nothing, each with 100,000
  connections open, the way a card that splits traffic by connection would feed
  them (two Xeon Gold 6526Y, 32 cores in all, the machine otherwise idle):

  | cores | checksums made and checked | left to the card |
  |---|---|---|
  | 1 | 0.94 million connections a second | 1.51 million |
  | 4 | 3.48 million | 5.41 million |
  | 8 | 7.37 million | 10.55 million |
  | 16 | 15.36 million | 19.48 million |
  | 32 | 28.41 million | 35.04 million |

  So ten million a second is eleven cores of this, or eight with a card that
  does the checksums: of the stack alone, with frames already in memory. The system's own TCP, through
  the same exchange one connection at a time and at the level of TCP segments
  only, does 0.35 million.
- **Against Linux's TCP**, by `scripts/flat-linux-test`, which needs no root: it
  makes a network namespace of its own with a tap device in it, carries frames
  between that and `net-flat-serve`, loses some on purpose when told to, and
  connects with ordinary sockets. Every one of these got every byte of every
  answer, and Linux counted no bad checksum in any:

  | connections | answer | frames lost each way | what happened |
  |---|---|---|---|
  | 2,000 | 128 bytes | none | 0.6 s, nothing sent twice by either end |
  | 2,000 | 128 bytes | 5% | Linux sent 676 segments again, this end 112 |
  | 500 | 128 bytes | 15% | 544 and 113; three connections given up by this end after their answers had arrived |
  | 300 | 200,000 bytes | none | 88 ms a connection |
  | 200 | 200,000 bytes | 3% | this end sent 849 segments again, 525 of them on the third repeat of an acknowledgement and not on the timer; 0.5 s a connection where the timer alone took 1.3 s |
  | 100 | 2,000,000 bytes | none | 1.7 s a connection |

- Judged also by code that shares nothing with it: `scripts/flat-capture-check`
  reads a capture of a run of the benchmark and finds every IP and TCP checksum
  right and every connection opened, exchanged and closed from both ends with
  every byte acknowledged, for answers of one segment and of four; `tcpdump`
  agrees on the checksums.
- What it does not do: there is no network card under it, and getting frames
  from one fast in a trust domain is the hard part; segments out of order are
  asked for again, not kept; no options but the largest segment
  and the window's scale (no timestamps; no selective
  acknowledgement); IPv4 with no options only; one core; and the application
  is one fixed answer. It is slow at moving much data (2 MB took 1.7 s on one
  machine). It has been tried against Linux only, and only as the side that is
  connected to.
- **The application is a function and a list of answers** (since the tables
  above, which were taken with one fixed answer). A connection sends one whole
  answer out of the list, bytes that do not change, and then the end of the
  stream, so it holds a number and not a copy, and what must be sent again is
  read from where it always was. `respond` is shown each run of bytes that
  arrives and names the answer or asks for more. `net-flat-serve http` is a
  small web server made that way; `scripts/flat-linux-test --http` fetches `/`,
  a megabyte and a page that is not there with Python's HTTP client, 300 times
  with 2% of frames lost, every one whole, and `curl` gets the megabyte in
  14 ms. With it one core does 1.13 million connections a second with
  checksums and a thousand open (1.62 without), measured while the builder's
  run had the machine.

- **What lies between it and a network card**, read out of the code and the
  firmware on 2026-11-22, nothing of it built or measured yet:
  - Today the guest reaches its card through the firmware's Simple Network
    Protocol (`boot/efi/platform.c`): one frame a call coming in, and going out
    one frame at a time with a wait for the driver to hand the buffer back. The
    card is QEMU's virtio-net, and behind it QEMU's own user-mode network, which
    is a small TCP/IP stack in one thread of QEMU. Neither end is made for speed.
  - The firmware also offers the card itself (`EFI_PCI_IO_PROTOCOL`), and in a
    trust domain its memory calls hand out pages the host can see
    (`IoMmuDxe`). A virtio-net driver of this project's own could sit on that:
    the rings are then plain memory, read and written in batches with no leave
    of the guest, and the host is only told when it asks to be. The driver's
    logic can be Lean. It needs a handful of things only C can do here (read
    and write a device register, get a page the host can see, copy to and from
    it). `CONTRIBUTING.md` allows that: C underneath the Lean, in `boot/` and
    `rt/`, that interprets no byte from the host and is written into
    `THREAT_MODEL.md`. (This entry first said the rules forbade new C. They do
    not, and `Kernel/Hw.lean` is already that interface, for the other target.)
  - On the host, a tap device with the kernel's vhost-net behind it in place of
    QEMU's user-mode network. This user may open `/dev/kvm` and
    `/dev/vhost-net`, and can make a tap in a network namespace of its own, as
    `scripts/flat-linux-test` does, so no root is needed to try it.
  - One core. The guest runs on the one processor the firmware starts it on.
    In a trust domain the firmware cannot start the others at all: it is built
    there with a library for one processor, and the rest wait in a mailbox for
    an operating system (`TdxDxe.c`, `MpInitLibUp`). The runtime's allocator is
    not made for more than one either. So more cores means more guests, each
    with one.
- **What today's path carries**, measured on 2026-11-22 with `scripts/net-ceiling`
  against the demo image (`tdx-os`: the system's TCP and a UDP echo, on the
  firmware's driver), in TDX, one run of five seconds each, the builder's run
  going on the same machine:

  | host side | UDP datagrams echoed a second | TCP connections a second |
  |---|---|---|
  | QEMU's own network | 5,580 | 403 |
  | a tap with vhost-net | 9,671 | 1,656 |

  With one datagram out at a time, 897 a second: the guest waits a millisecond
  when it finds no frame. So a frame costs about a tenth of a millisecond on
  this path whatever is behind the card, and the trial TCP, which does a million
  connections a second from memory, is several hundred times faster than
  anything that can reach it. The driver is what to change first; the host's
  side cannot be measured for its own limit until something in the guest can
  keep up with it. (The tap and vhost-net need no root: `--tap` makes a network
  namespace for the run.) The same test on the image as it was before the fault
  in closing was mended made 10 connections a second against Linux: each waited
  a second to close.

- **Lean can reach a PCI device on this target** (2026-11-23). `boot/efi/hw.c` is
  the C half of `Kernel/Hw.lean` here, on the firmware's PCI protocol: any
  device's configuration as numbers; for one device claimed from the firmware's
  drivers, its registers by window and offset in one, two or four bytes, and an
  arena of 8 MB shared with it, reached only by checked copies, one of them into
  an array that is already there. `pci-probe` finds the virtio network card,
  reads its capabilities, claims it, and reads what it offers: in the emulator
  and in TDX alike five capabilities in one window of 16 KB, three queues of 256
  entries, its Ethernet address, and a page of shared memory that holds what is
  put there. In TDX it offers one thing more than in the emulator, the bit that
  says its memory must be the kind the host can see. `scripts/test-efi tdx`
  passes on the demo image built with the changed `platform.c`. Not built or run:
  the `evm/` images with it (a run of the builder has those files in use), and
  nothing drives the card yet.

- **The trial TCP on a card of its own, in a guest** (2026-11-23).
  `Kernel/Net/VirtioNet.lean` is a driver for the virtio network card written
  for batches: buffers set up once, everything the card has finished taken in
  one go and each frame copied once, the host told once a batch, nothing
  allocated. `flat-os` is the trial TCP's small web server on it, with no
  firmware network driver under it.
  - `scripts/flat-linux-test --guest tdx` runs it in a trust domain on a tap
    device with the kernel's vhost-net (no root) and fetches its pages with
    Python's HTTP client and `curl`: 3,000 requests, a megabyte in every third,
    32 at a time, in 2.0 s; every answer whole; nothing sent again by either
    end; no bad checksum counted by Linux or found by `tcpdump` in a capture
    of 317,000 frames. That is a gigabyte in two seconds from one processor.
    In the emulator, 300 requests whole.
  - It did not start that way. The same 3,000 took 12.7 s, one connection 11.6 s
    of it. Two things, both in the stack and neither in the driver. It wrote
    more frames in one go than the card has buffers and the driver dropped what
    did not fit after a third of a millisecond: the driver now waits some tens
    of milliseconds, and the stack holds an answer back when there is no room
    to write it and goes on when the sweep or an acknowledgement comes round.
    And after a timer it sent one lost segment again and no more, so that a run
    of 64 lost together cost 64 timers: now everything from the oldest
    unacknowledged byte is taken for lost and follows as the window reopens.
    With that the runs against Linux with frames lost on purpose are quicker
    too (200,000 bytes at 3% lost: 0.38 s a connection where it was 0.5).
  - Not done or not known: how many connections a second this carries, since
    nothing here can ask fast enough (next: something that can); what a card
    that misbehaves on purpose can do; more than one queue; the card is told
    once a batch whether or not it needs telling.

- **Connections a second, end to end, in a trust domain** (2026-11-23).
  `flat-gen` is a second guest on the same driver that opens connections to
  `flat-os` at one rate after another and keeps nothing about any of them: each
  frame that comes back says what to send next, and when a connection began is in
  its first sequence number, so how long each took is known without a table.
  `scripts/flat-load tdx` runs the two, one processor each, joined by a bridge
  between their tap devices with vhost-net behind each, in a network namespace
  (no root), each QEMU kept to two host cores of one socket. Each connection is
  a request for a page of 106 bytes: seven frames. Third second of four at each
  rate:

  | opened a second | answered | under 1 ms | 1 to 8 ms | over 128 ms |
  |---|---|---|---|---|
  | 50,000 | 50,000 | 48,805 | 1,195 | 0 |
  | 100,000 | 100,000 | 98,404 | 1,596 | 0 |
  | 200,000 | 200,000 | 197,840 | 2,160 | 0 |
  | 300,000 | 280,648 | 0 | 254,455 | 25,404 |
  | 400,000 | 256,917 | 0 | 189,807 | 61,649 |
  | 600,000 | 21,500 | 0 | 9,286 | 10,502 |

  So one processor in a trust domain takes 200,000 connections a second with
  nearly all of them answered inside a millisecond, and about 280,000 at most.
  Past that it does worse the more it is asked: it answers every SYN it is
  sent, and the connections it has cannot finish. Against 403 connections a
  second on the firmware's driver and QEMU's network, and 1,656 on the
  firmware's driver and the same tap.
  - At the most, both guests' vhost threads in the host's kernel are at 100% of
    a processor each (`top`), so the limit at 280,000 is at least the host's
    side; the guests never idle, so whether they have room left cannot be seen
    from outside.
  - **Leaving the guest is not the cost.** The driver tells the host of a queue
    only when the card does not say it is looking already, and counts both:
    over a whole run, 52.6 million frames in and out and the host told 204,796
    times, one call for every 257 frames (one for every 110 at 50,000
    connections a second, fewer the busier it is). The most it answers did not
    move with that (261,000 to 269,000 at 300,000 opened), so the limit is the
    work the host's kernel does a frame, about two million frames a second
    through each guest's vhost thread, and not the guest's calls.
  - **More guests, more connections.** `scripts/flat-load tdx --pairs N` runs
    N servers and N generators, each a trust domain with one processor, each
    pair on a bridge of its own and each guest on two host cores (its own and
    its vhost thread's). The third second at each rate, added up:

    | pairs | host cores | all answered at | most answered a second |
    |---|---|---|---|
    | 1 | 4 | 200,000 | about 280,000 (232,000 after the fuller TCP) |
    | 2 | 8 | 100,000 (394,045 of 400,000) | 480,408 |
    | 4 | 16 | 800,000 | 965,006 |
    | 8 | 32 | 800,000 (1,500,117 of 1,600,000) | 1,813,322 |

    Two pairs were run before the stack measured round trips and scaled
    windows, four and eight after. Eight pairs are every core of the machine,
    one thread of each, and half of them are the generators': the servers'
    side of 1.8 million a second is eight guests on sixteen cores. One of the
    eight servers took half what the others did; something else was running
    (the node, and a guest of the builder's that is left up). With four
    pairs, 781,169 of 800,000 a second were answered inside a millisecond.
    - What this is not: one guest with many processors. Each guest has its
      own address, its own table and its own attestation, and something
      outside must share connections out between them; here each generator
      simply has its own server.
  - **With a program that polls in place of the kernel's thread, twice as
    much** (2026-11-23). `scripts/flat-load tdx --backend dpdk` joins each
    pair's two cards through DPDK's `testpmd` (25.11, Ubuntu's packages
    unpacked in a directory of the user's and named by `SILO_DPDK`; nothing
    installed, no root, no huge pages), which QEMU gives the guests' memory
    as vhost-user has it. It works with a trust domain. The guest never has
    to tell the host anything (0 calls in 82 million frames). The third
    second at each rate, one processor a guest:

    | pairs | opened a second | answered | under 1 ms |
    |---|---|---|---|
    | 1 | 400,000 | 399,266 | 391,632 |
    | 1 | 500,000 | 499,356 | 483,192 |
    | 1 | 600,000 | 591,437 | 43,973 |
    | 1 | 800,000 | 370,992 | 175,099 |
    | 8 | 2,400,000 | 2,394,346 | 2,367,864 |
    | 8 | 3,200,000 | 3,179,414 | 2,819,168 |
    | 8 | 4,000,000 | 3,892,052 | 486,626 |
    | 8 | 6,400,000 | 1,412,424 | 328,776 |

    So one trust domain on one processor answers half a million connections a
    second with nearly all inside a millisecond, and eight answer 3.2 million;
    3.9 million is the most. A pair takes three busy host cores this way (the
    two guests and the poller, which carries both directions for both) where
    the kernel's way takes four.
    - Two things had to change in the guest for it. A poller keeps no queue
      before the card, so what the card's ring cannot hold is lost: the ring
      is 1,024 buffers there (QEMU's most) where it was 256. And asked for
      more than it can do the server lost frames of connections it had begun,
      each then holding a place for a timer, and with 1,024 places it soon
      answered a twentieth of what it could: `flat-os` now allows 8,192 open,
      and when a batch found the ring full and an eighth of it was SYNs it
      answers no SYN in the next batch. On the kernel's path the same change
      makes the fall-off past the most gentler (215,000 answered of 600,000
      opened, was 36,000 after the fuller TCP).
    - Past one and a half times what it can do it still falls far (86,000 of
      a million opened, one pair): the generator never sends anything again
      and never slows, which no real crowd of clients does, and this has not
      been tried with clients that do.
    - Not known: what a second queue would give; whether
      the memory QEMU hands the poller in a trust domain is only what the
      guest has made host-visible (it should be, and the guest gives the host
      nothing else, but this was not looked at from the host's side). 29 of
      DPDK's 230 small packages did not come down (the mirror was slow); none
      of them is one `testpmd` loads here. Those fetched outside `apt` were
      checked against the index's SHA-512.
  - **Which of the three was the limit there, and what it is now: 800,000 a
    second for one trust domain, 6.5 million for eight** (2026-11-23, later).
    The table above is as it stood. Each guest now counts its turns and those
    with nothing to do, and `flat-os` times its four parts by the processor's
    counter (`Hw.ticks`, new). At 590,000 the generator was idle most turns, a
    second core for the poller changed nothing (`--poll-cores 2`), and the
    server was never idle: the server, then. Of its time, 53% was the TCP, 26%
    giving frames to the card and 17% taking them. What was found and done:
    - **The driver's two loops made several small objects a frame.** They
      were a `for` and a `while` with variables, which Lean carries from turn
      to turn in objects it makes; they are now functions that call themselves
      with plain numbers, as the TCP's always were, and the length of a frame
      is written with one call (`Hw.store32`) where it took two. Giving fell
      from 26% to 4%, taking from 17% to 12%.
    - **A third of the checksumming was reading back what had just been
      written.** The sums of the headers are made from the values now; only
      the payload is read. In memory 865,000 connections a second became
      920,000; `tcpdump` finds all 20,000 checksums of a capture right.
    - **The generator opened a millisecond's worth of connections at once**,
      600 SYNs in one burst at 600,000 a second, which no ring holds; it opens
      by the processor's counter now, a few a turn. Most of what looked like
      the server falling apart past its most was this.
    - **Writing a line to the console takes a guest about a millisecond**, and
      both wrote one a second: each line lost some hundreds of connections.
      They keep what they have to say until the run is quiet.
    - The server now lets SYNs go when two batches running found a quarter of
      the ring in use and an eighth of the second is SYNs.

    The third second at each rate, with `--backend dpdk`:

    | pairs | opened a second | answered | under 1 ms |
    |---|---|---|---|
    | 1 | 500,000 | 500,000 | 493,051 |
    | 1 | 800,000 | 798,756 | 749,610 |
    | 1 | 1,000,000 | 807,205 | 616,331 |
    | 1 | 1,500,000 | 852,548 | 634,532 |
    | 8 | 4,800,000 | 4,799,640 | 4,676,792 |
    | 8 | 5,600,000 | 5,586,593 | 5,220,162 |
    | 8 | 6,400,000 | 6,282,681 | 5,198,889 |
    | 8 | 12,000,000 | 5,872,225 | 4,046,150 |

    None took longer than 2 ms up to 800,000 for one pair. Of 21 million
    connections in the one-pair run the server sent 1,037 segments again. At
    its most the server spends 83% of its time in the TCP, 12% taking frames
    and 4% giving them. On the kernel's path the most is now 332,000 (it was
    280,000), where the vhost thread is still the limit.
    - Not done: the copy the runtime gives Lean's arrays is still a loop a
      byte at a time (`rt/bare/libc.c`), which a megabyte answer goes through;
      it was left alone because changing it changes the builder's measured
      image. The driver's own copies use the processor's instruction for it.
      The Nitro target's `rt/bare/hw.c` has none of `load16`, `store16`,
      `store32` or `ticks`; nothing there uses them.
    - After it, `scripts/test-efi` passes in the emulator and in TDX, and the
      builder's image rebuilt is still `9dbd42e7…d731193c`.
    - Not known: what limits eight pairs at 6.5 million (they are every core
      but eight, and the pollers share sockets with the guests); how the TCP's
      83% divides, beyond what the hosted profile says (45% the per-frame
      logic, 29% checksums before this, 15% writing frames, 9% hashing).
  - **Asked for more than that, it now falls off slowly and not at once.**
    `Tuning.busy` stops SYNs being answered while more than so many connections
    are open (1,024 in `flat-os`), so that what has begun is finished first.
    Opened at 400,000, 500,000 and 600,000 a second it answers 255,000, 210,000
    and 183,000, where without the limit it answered 257,000, 145,000 and
    21,000; and almost none now takes over 128 ms. At 800,000 and beyond it
    still answers few (45,000): the SYNs alone fill the host's path, and what
    is lost there is lost before the guest sees it.
  - Not known: the same outside
    a trust domain, for which there is no profile but the emulator; how often
    the guest has to call the host a frame, which `perf` would say and needs
    root here (how often it tells the host is counted now, above; what else
    makes it leave is not). The times are in whole milliseconds, by a clock that is the
    processor's own counter.
  - **A fault that only two processors showed.** With each QEMU on one host
    core the test was clean to 100,000 a second. Given two each, so that the
    guest and the kernel's thread for its card ran at once, the server took
    thousands of frames twice, and at 100,000 a second stopped answering. A
    queue's position is two bytes; the driver copied them one at a time while
    the other side changed them, and now and then got one old and one new, a
    position 256 away. `Kernel/Hw.lean` has `load16` and `store16` for it now.
    The runs against Linux before that had the fault too and mostly did not
    show it; some hundreds of errors Linux counted in one early run of 3,000
    requests, which no checksum explained, were very likely this.

- **The round trip is measured** (2026-11-23), as RFC 6298 has it, and the wait
  before sending again follows it between `Tuning.waitLeast` and `waitMost`.
  One byte at a time is timed, the first of something sent for the first time,
  and nothing is taken from a byte that was sent twice. It fits in the 64 bytes
  a connection has: eight of them, found by keeping the wait as what it is
  worked out from and the number of the answer in sixteen bits.
  `scripts/flat-linux-test --http --delay 300` puts 300 ms between Linux and
  the stack. Twelve requests, four of them for a megabyte: with the wait fixed
  at 200 ms (`--fixed-wait`) segments were sent again 34 times on the timer
  and 28 on repeated acknowledgements, every one of them for nothing; measured,
  5 and 4. In memory a connection costs about 6% more (914,000 a second on one
  core against 973,000, while other work ran on the machine).
  - The byte being timed was first kept as sixteen bits of its number; it has
    its whole number now that a connection has the room (below).
  - **The handshake is timed too, with nothing kept.** A TCP with a table times
    its SYN-ACK; this one answers a SYN from a cookie and keeps nothing. So six
    bits of the clock, in steps of 16 ms, now go in the cookie beside the two
    for the segment size, hashed with the rest; when the cookie comes back, how
    long it took is the connection's first round trip (when it is a step or
    more). Over the same 300 ms path nothing at all is then sent again for
    nothing: 0 and 0, against 42 and 35 with the wait fixed. The cookie's hash
    was 24 bits for that where it had been 30 (and is 22 now, below).
- **Windows past 64 KB, and a proper rule for this end's own** (2026-11-23).
  - The peer's window is read scaled as its SYN said. The shift is four more
    bits in the cookie, exactly as said: a first try kept it rounded down in
    two bits, and against this machine's Linux, which shifts by 10, read an
    eighth of the window and was slower than before. The cookie's hash is now
    22 bits (Linux's leave 24): one guess in two million opens a connection
    from an address not the guesser's, and the handshake is timed in steps of
    64 ms. This end's own window is not scaled; it takes requests.
  - This end's own window follows RFC 5681 without the inflating: a segment
    more an acknowledgement until a segment is first lost, half when one is
    seen lost, one segment on a timer, and a segment more a round trip once
    back at half of where it was. Before, it grew a segment an acknowledgement
    always, which after a loss is much too fast for anyone sharing the path.
  - A connection is 128 bytes now, not 64: there was no room left, and what
    is still to come (segments kept out of order, IPv6) needs more than this.
  - `--window SEGMENTS` sets `Tuning.mostWindow` in the Linux test. A megabyte
    over 300 ms: 2.4 s with 1,024 segments allowed, 4.2 s with the 64 that is
    still the default, 5.4 s before any of this. Nothing sent again for
    nothing in either.
  - What it cost: in memory, 865,000 connections a second on one core with
    checksums where it was 973,000 before round trips were measured (1.16
    million without, from 1.24). In a trust domain one run answered 232,000
    at the most where earlier runs answered 262,000 to 280,000, and 200,000 a
    second still all answered: so the guest's own work is part of that limit,
    not only the host's thread. With frames lost it was at first slower than
    before at moving a megabyte (60 of them with 2% lost: 5.6 s, was 3.1), the
    price of no longer opening the window fast after every loss.
  - **Several lost out of one window no longer cost a timer** (RFC 6582).
    Once a segment is seen lost, an acknowledgement that moves but stops
    short of what had been sent by then names the next lost one, and it is
    sent again at once. The same 60 megabytes with 2% lost: 1.5 s, and the
    timer fired 23 times where it had 92. With 10% lost each way 30 megabytes
    still all arrive, in 27 s. (An earlier line here said keeping segments
    that come out of order would win the speed back. That is for what this
    end receives; for what it sends, this was the thing.) Still without
    selective acknowledgements, which would say all the holes at once.
  - **A window shut to nothing is tried** (2026-11-23). A peer that stops
    reading shuts its window, and says so again when it opens; if that word
    was lost this end waited for ever. Now one byte is sent against a shut
    window, and again at the pace of the timer for as long as the peer
    answers; a peer that stops answering is reset after `tries` like any
    other. `scripts/flat-linux-test --http --stall 15` asks for a megabyte
    over a connection with room for 4 KB and reads nothing for 15 s: whole
    with none lost, whole with 10% of frames lost each way (in 57 s), whole
    against the guest in TDX. Not shown: the same test failing before the
    change (with nothing lost it passes without it). A peer may hold a
    connection open this way for as long as it likes, which costs this end
    128 bytes and a byte every three seconds; there is no setting yet for
    how long that may go on.
  - **A connection can carry more than one request** (2026-11-23). The
    application may say that the connection stays open after its answer
    (`Flat.sendOn`); the answer then has no end of stream after it, and when
    it is all acknowledged the connection is as it was before the request.
    The segment that acknowledges the last of an answer usually carries the
    next request, and that is taken from it. A connection open and asked
    nothing for `idle` is closed, not reset. The small web server, now in one
    place (`Kernel/Net/FlatHttp.lean`) for the hosted server and the guest,
    keeps a connection open as HTTP/1.1 has it unless the request says
    `Connection: close`, and waits for a request's empty line before it
    answers.
    - Against Linux: 300 connections of twelve requests each, pages and
      100 KB in turn, all whole; 100 such with 3% of frames lost each way,
      all whole; a connection left open after its answer is closed by the
      server after 10 s; and the same against the guest in TDX (1,500
      connections of eight).
    - In memory, one core, checksums on: 2.0 million requests a second at
      ten a connection and 2.5 million at a hundred, where one a connection
      is 1.07 million.
    - In a trust domain on the polling backend, one processor a guest
      (`scripts/flat-load tdx --backend dpdk --keep 16`): 2.1 million
      requests a second all answered, about 2.25 million at the most. Eight
      guests: 14.4 million all answered, 16.5 million at the most.
    - One request a connection costs more than it did, since the request now
      says `Connection: close` and the server looks for that: 790,000 of
      800,000 a second answered for one guest (was 798,756) and about 800,000
      at the most (was 850,000); eight guests answer 5.6 million at the most
      (was 6.5).
    - **The TCP's main function is the dearer for every line in it, reached
      or not.** With connections kept open added it was 12% slower at one
      request a connection, though none of the new lines ran. Taking out of
      it into functions of their own what is seldom reached or holds an
      answer (whether an answer is all acknowledged, an answer's size, the
      sending of segments, a new connection's record, the arithmetic of a
      round trip, the answer to a SYN, the check of a cookie) gave all of it
      back and more. In memory on a quiet core, best of five: 1.28 million
      connections a second and 3.55 million requests a second at fifty a
      connection (it was 1.23 million connections before connections could be
      kept open). In TDX on the polling backend after it: one guest answers
      799,988 of 800,000 connections a second and 2.1 million requests a
      second of 2.1 million at sixteen a connection (2.4 million at the
      most); eight guests 6,386,301 of 6.4 million connections and
      16,800,494 of 16.8 million requests (18 million at the most). The
      figures a few lines up are from before this.
      Writing back only the fields of a connection that had changed was tried
      too, and was no faster.
    - Earlier figures here for the stack in memory (865,000 to 973,000
      connections a second) were taken with the benchmark free to move
      between cores and other work running; pinned to a quiet core the same
      builds are about a quarter faster.
    - What it does not do: take a second request sent before the first is
      answered (it is not acknowledged, and comes again on the peer's
      timer); HTTP/1.0's closing by default; a request with a body. The
      generator's times are not kept for requests after a connection's
      first.
  - Not run against anything but Linux; not run with a peer that does not
    offer to scale (the generator guest is one, and it is answered).

## On Google Cloud's trust domains

What this is for: the builder is to run where others run theirs, on Compute Engine's TDX machines (the
C3 series), as well as on the machine it was made on. There the firmware is Google's and stays; the
card is Google's own (gVNIC), for which there was no driver here; and a quote has to be asked for
by the guest itself.

- **The OS's EFI image starts in a trust domain there** (2026-11-23). `scripts/gce-image` puts an EFI
  application on a disk image of the kind Compute Engine takes (a gibibyte, a GPT, one FAT32 partition,
  the application at `EFI/BOOT/BOOTX64.EFI`; the same bytes for the same application). The probe built
  for the virtio card (`pci-probe`, TDX profile), as such an image on a `c3-standard-4` with TDX in
  us-central1, Secure Boot off: Google's firmware loaded it from the NVMe disk, it said it was in a
  trust domain, and listed five PCI devices before stopping for want of a virtio card, as it would:
  8086:1237, 8086:7110, 8086:7113, **1ae0:0042** (class 020000, the network card) and **1ae0:001f**
  (class 010802, the NVMe disk). So the firmware's console reaches the serial port, its PCI protocol
  answers, and the TDX check passes there. The machine was up three minutes and deleted.
- **What a trust domain there gives, as `gcp-probe` found it** (2026-11-24, `c3-standard-4`, TDX).
  - Google's firmware has no network driver for the machine's card: there is nothing to borrow, and a
    driver of this project's is needed from the first packet.
  - The measurements: MRTD `f21e6b48…1731e5d3` is Google's firmware; RTMR0 `48ab35e1…682f9693` and
    RTMR1 `657ca4a1…7f287454` are filled, and the application the firmware starts is in them; RTMR2 and
    RTMR3 are nothing. Which events make RTMR1, so that an image can be checked against it, has not
    been worked out.
  - The card (1ae0:0042, revision 0) can be claimed from the firmware and its registers read through
    `Kernel/Hw.lean`; three windows of 4,096, 256 and 1,048,576 bytes; memory can be shared with it.
- **A driver for Google's card, and the trial TCP on Compute Engine over the Internet** (2026-11-24).
  `Kernel/Net/Gvnic.lean` drives the card in its older way of working (GQI, with pages told to the
  card beforehand), looking and never interrupted, with the batches `VirtioNet` has; `FlatGce.lean`
  (image `flat-gce`) is the small web server on it, and `scripts/gce-try` starts an image on a machine
  there and prints its console.
  - On an ordinary machine (`n2-standard-2`, not a trust domain, the emulator's profile of the image):
    the card came up, sent and received; from this machine over the Internet `GET /` got its page, a
    page not there got 404, and a megabyte came in 0.29 s, three times, with nothing sent again.
  - **In a trust domain** (`c3-standard-4`, TDX, 2026-11-24): it works. Image `flat-gce`
    `497a7ea3…e6297325`, Google's firmware under it. From this machine over the Internet: `GET /` got
    its page and a page not there 404; a megabyte came in 0.22 to 0.30 s, five times; 4,000 requests
    on 16 connections kept open were all whole (12 ms each at the median, which is the distance);
    40 megabytes, 8 at once, all whole in 1.4 s (229 megabits a second); the guest sent 90 segments
    again in all of that and reset nothing.
  - Two things stood in the way there, and neither was in the first driver.
    - **The C3 card moves nothing the older way.** It takes that way's every command, lists it among
      its options, makes the queues, and no frame is ever sent or arrives. It has a newer way (DQO,
      with addresses as they are), which Linux and DPDK take there, and the driver now has it and
      uses it when a card lists it. Shown apart from the trust domain: on a C3 that is not one the
      newer way worked at once.
    - **In a trust domain the doorbells have to be written by the processor itself.** With the newer
      way in place the trust domain still moved nothing, where the same machine outside one did. The
      firmware, in a trust domain, has the host carry out every register access it is asked for; the
      card's doorbells there are hardware and do not hear of it. `Hw.writeDirect` stores to the
      register as an operating system would, and with that the first frame was sent.
    - And one that was only met there: told its packet size (as DPDK tells it), the card in a trust
      domain starts over, three times of three; outside one it does not. The newer way leaves that
      command out, as Linux does unless the size is to change.
  - What was learnt on the way: the card gives 64 pages for sending where 512 was expected, so frames
    go in places of 2,048 bytes taken in turn and not one a descriptor; told that every receiving
    place is its own it takes none (one fewer is handed over); it must be told its packet size before
    queues are made; a command can take longer than a second.
  - Compute Engine's networks carry packets of 1,460 bytes: `flat-gce` keeps segments to 1,420. Its
    address is the machine's, given when the machine is made (a subnet 10.0.2.0/24 and the address
    10.0.2.15); nothing here asks the network for an address.
  - Opened to this machine's address only, by a firewall rule made for it; nothing of it is public.
  - The final driver was run again the older way on an `n2-standard-2` (pages, two megabytes in
    0.26 and 0.30 s), so both ways are tried as committed.
- **The path the builder will have there, measured with Linux at both ends** (2026-11-24, a
  throwaway `e2-medium` in the same subnet, since deleted). From this machine to it: 12.7 ms there
  and back, nothing lost in five. A request of 2.5 MB up and 30 KB back took 64 ms at the median
  on a connection kept open and 135 ms on a new one each time (5 MB: 94 and 151 ms). From it to the
  four relays, a connection opens in 14 ms (Flashbots), 37 (Ultrasound), 32 (Aestus) and 28 to 31
  (Titan), and TLS is up 66 to 89 ms after starting. So the line can carry a round's request in
  about a sixteenth of a second, if the builder's TCP were as good as Linux's and the connection
  were kept; neither is so yet. The system's TCP has one segment on its way at a time and takes
  in 8 KB at a time, which the emulator's network on this machine hid, and the host's program
  opens a connection for every request.
- **The system's TCP over such a path, as it is** (`scripts/tcp-linux-test`, which runs it as
  the process `net-tcp-serve` against Linux's TCP with delay added; 2026-11-24). 2.5 MB up and
  30 KB back with 12 ms there and back: **4.2 s** a request (Linux to Linux over the real path:
  0.064 s). 1 KB up and 130 KB back with 40 ms: 3.7 s. With no delay: 0.22 s. These are the
  numbers the work on it has to bring down before the builder can be fed over the internet.
- **The system's TCP made fit for such a path** (2026-11-24). It offers a window of 2 MB with
  the scaling option, keeps what comes ahead of a gap, has as many segments on their way as the
  peer's window and one of its own allow (ten at first, RFC 6928), measures the round trip for
  its timer (floor 200 ms) and sends a lost segment again on three repeated acknowledgements
  (NewReno). Measured:

  | | before | after |
  |---|---|---|
  | the builder's guest in a trust domain, a request of 2.7 MB of mainnet coming in over 12 ms (`evm/scripts/run-fixtures tdx --tap --delay 12`), new connection | 4,401 ms | **100 ms** |
  | as a process against Linux, 1 KB in and 130 KB out over 40 ms, connection kept (`scripts/tcp-linux-test`) | 3,674 ms | **60 ms** (175 the first time, while its window opens) |
  | as a process, 2.5 MB in over 12 ms | 4,233 ms | 183 ms, of which some 160 are the test's own carrying of frames |

  With frames lost each way the same requests come whole: at 0.5% lost, 2.5 MB in takes 1.7 s
  and 130 KB out 0.29 s; at 2%, 3.8 s and 0.58 s. Taking in under loss is slow because the
  sender has to find each lost segment a round trip at a time: selective acknowledgements
  (SACK) are **not done**, neither said nor read. The real path lost nothing in the
  measurements above, so this is left until it shows. Also not done: acknowledging every
  second segment instead of every one; restarting slowly after a connection has been idle.
  - Run on it: `net-tcp-test` (now with scaling, many segments on their way, recovery by
    repeats and by timer, the store of what came early and its bound, and two endpoints
    talking through a path that loses, repeats and reorders, six seeds); fixtures, limits and
    the key check in a trust domain, behind the emulator's network and over the tap with
    12 ms; `scripts/test-efi` dev and tdx.
  - Run since, on the image as it ended up: slots against the stand-in relay, 25 and then
    1,000, and connections out over a real distance on Compute Engine (all below);
    `evm/scripts/check-secret-code tdx`.
- **The builder's image runs in a trust domain there** (2026-11-24). `Kernel/Net/Wire.lean` now
  drives either card and says what is around the one it finds, so the image is the same one that
  runs here: on a `c3-standard-4` with TDX it brought Google's card up, took 10.0.2.15, and served
  port 5005 to this machine over the internet.
  - `evm/scripts/run-fixtures tdx --at ADDRESS --key`: every fixture the expected answer; the
    builder's key the same twice; a bid whose signature verifies.
  - Five build requests of mainnet (2.7 to 13.8 MB, `--from`), each the expected answer. By the
    guest's clock they took 92 to 205 ms to arrive (2.7 MB: 92 and 97 ms; 13.8 MB: 205 ms), each
    on a new connection.
  - The guest asked each of the four relays for its public list of coming proposers, itself, twice:
    all eight answered whole, in 0.20 to 0.41 s as seen from here. So names are looked up at the
    metadata server, the way out is found, and TLS to the relays holds from there.
  - **It computes slower there.** The same request took 4.4 s of the guest's time there and 2.2 to
    3.1 s in a trust domain here (the smallest of the five; the others in proportion). The machine
    there is a Sapphire Rapids (Xeon 8481C), this one an Emerald Rapids (Gold 6526Y), and the
    builder uses one core. What a round of the builder costs there is not measured yet; it is the
    next thing to read once the host's program can feed a guest that is not on its own machine.
  - A block that pays the proposer nothing is no longer sent (three were, and were refused, in the
    second live hour).
  - **Thirty slots of the builder there, fed from here, nothing posted** (2026-11-24, blocks
    26485229 to 26485258; `builder/shadow --guest ADDRESS --live --guest-sends --hold --rebid`,
    which keeps one connection to the guest and tells it to send to no relay). 150 blocks built
    and bid for, **every one judged valid by the node here and its signature good**; five rounds a
    slot at the median (one to seven), where the same on this machine has eight. A round took
    1.35 s: the request, 2.8 MB at the median, was 122 ms in coming by the guest's clock (47 at
    the least, 221 for one in ten, 419 at the most), and the guest took 0.51 s over a block
    (0.93 for one in ten). The record is `/data/eth/shadow/gce1/`.
    - Why 122 ms and not the 64 that Linux managed to Linux on a kept connection: this machine's
      TCP starts slowly again after a connection has been quiet for a second
      (`net.ipv4.tcp_slow_start_after_idle`), and rounds are more than a second apart. Turning
      that off needs root here. Not done.
  - **A hundred slots more, on the image with the quote and the card's starting over**
    (2026-11-24, blocks 26485374 to 26485473, nothing posted): 573 blocks, every one valid and
    signed; six rounds a slot at the median (two to eight); a round 1.04 s at the median and
    1.53 for one in ten. The request was 132 ms in coming at the median, 275 for one in ten and
    1.4 s once (a segment lost on the way, most likely, which without selective
    acknowledgements costs a timer); the guest took 0.45 s over a block, 0.74 for one in ten.
    One slot's last block came back 0.35 s after the slot had begun: the round before it had
    been a slow one. Sent for real it would have been a bid too late, which a relay refuses.
    - On this machine the same image, against the stand-in relay: 25 slots, 175 blocks sent,
      all valid and the stand-in's copy the same, seven rounds a slot, a round 0.74 s.
  - **Half the starts failed, and it was this driver's doing.** Of some ten starts of the image
    on 2026-11-24, five ended with a command to the card never answered and the machine
    stopped; with retries added, one start failed five tries running, and another came up
    and then brought its card up again every second for two minutes. Watching the card while
    nothing was asked of it showed the pattern: a tenth of a second after it had been given its
    counts and doorbells, its count of commands done was back at nothing (289 million ticks
    in, on three starts); a second later its status asked for a reset. The cause: the driver
    reset the card before using it, as Linux's driver does not for a card nobody has driven.
    The card says at once that it is reset and carries the reset out a tenth of a second
    later, taking the fresh set-up with it; and the look the machine now takes once a second
    obeyed the request for a reset that followed, which began it again.
    - Now: a card nobody has driven is not reset. One that has been is reset and then left
      alone for half a second. Kept from the search: a watched pause before queues are made,
      a command given up on as soon as the card's count has gone back, bring-up tried again
      for up to most of a minute, a look once a second while running at whether the card has
      started over or wants to, and no second bringing-up within ten seconds of one.
    - Not seen yet: a card that starts over for a reason of its own while the machine runs.
  - **The guest asks for its own quote** (2026-11-24; `Kernel/Quote.lean`, "JQUO1" in
    `evm/Evm/Attest.lean`). There is no quoting service of ours beside a machine on Compute
    Engine, so the guest hands a report to its host by the call the specification has for it
    and reads the quote back. On this machine, with QEMU pointed at the quoting service here
    (`SILO_TDX_QGS`), a quote of 5,243 bytes in 10 ms; on Compute Engine one of 8,000 bytes in
    90 ms as seen from here. Both pass every step of the page's own check
    (`evm/demo/verify.js`) up to Intel's root. `builder/shadow --guest` now keeps such quotes
    of the guest's two keys beside its log.
  - **RTMR1 worked out from the image's file** (2026-11-24; `scripts/gce-measure BOOTX64.EFI
    [QUOTE]`). Google's firmware logs what it measures, and a stock Linux trust domain there
    was started for a minute to read that log. Into RTMR1 go four things: the words "Calling
    EFI Application from Boot Option", a separator, the disk's partition table, and the
    application by its Authenticode hash. The disk is made the same for the same application
    (`scripts/gce-image`), so all four follow from the file. For the builder's image as it ran
    there the script gives 59560425…c2a50579, and that is the RTMR1 in the guest's report and
    in the quotes of its keys. RTMR2 and RTMR3 are nothing, as expected of a program that
    never leaves the firmware. MRTD there, f21e6b48…1731e5d3, is the firmware's, and Google
    keeps a signed statement under that very name
    (`gs://gce_tcb_integrity/ovmf_x64_csm/tdx/`). RTMR0 (the machine's configuration as the
    firmware measured it) is not worked out.
    - **Google's statement for the firmware is checked** (2026-11-24; `scripts/gce-firmware
      QUOTE`). It fetches the statement for the quote's MRTD and has `openssl` check that it
      is signed by the key in the certificate it carries (RSA-PSS, SHA-256), that the
      certificate is signed by Google's root for this (`GCE-cc-tcb-root`, fetched from
      pki.goog and held to a SHA-256 written in the script), and reads the statement itself
      (a protocol buffer of a few fields) for the MRTD. For the quote of the guest running
      there all three hold; the statement is of 2026-07-31. With one byte of the statement
      changed it fails; for a quote made on this machine, whose firmware was built here,
      Google has no statement and it says so and fails. Taken on trust: the root's hash, which
      is what pki.goog served that day.
    - So a quote can now be checked against an image by anyone with the image's file, in one
      command: `scripts/gce-check BOOTX64.EFI QUOTE` runs the page's own check of the quote's
      signatures up to Intel (`evm/demo/check-quote.mjs`, under node), then
      `scripts/gce-measure`, then `scripts/gce-firmware`, and fails if any does; given the
      quote of the guest running there and another image's file, it fails. RTMR0 was the same on every start looked at
      (48ab35e1…682f9693, a `c3-standard-4` in us-central1), which is seen and not derived.
      (Since done, below: a page that does it for someone without the repository; the image
      built twice, and on another machine, with the same file each time.)
  - **1,000 slots on this machine on the image that then went there** (2026-11-24, 15:06 to
    18:25 UTC, blocks 26485801 to 26486799, in TDX against the stand-in relay;
    `builder/shadow --guest-sends --rebid --ready 0.7 --finishing 0.25 --relay-wait 1500 --slots
    1000`; the image `9ca65883…a5ddbd31`, the stand-in's `a55c66db…a8a712e9`; the record
    `/data/eth/shadow/gate1000i/`, which says the tree had changes not committed: they were
    committed a minute after it began, as `b680bf5`). This is the first long run on the new TCP,
    on `Wire` and with the look at the card once a second.
    - 999 slots had a block sent. The one without was the first: the run began 12.3 s into
      it, and its one block was not sent for being too late.
    - 6,573 rounds; 6,566 built a block and 6,415 were sent (143 kept for paying no more than
      one already sent, 7 ended too long after their time, 1 that paid the proposer nothing).
      **Every block sent was judged valid by the node, was the same at the stand-in, and had
      a good signature**; none was ready after its slot began; the stand-in answered 200 to
      every one, and no post went unanswered (two had in the run before, one in the 25 slots
      above).
    - Seven rounds built nothing for want of a node of the state's tree when the block was
      ended (status 6; six of them a slot's first round, one a last), where the run before
      had one in 7,782. `build-why` on the kept requests (with the 69 bytes before "JBLD1" taken off, which it does
      not do itself) says each ran its transactions and fell short at the end. The round
      after built in each case.
    - Seven rounds a slot at the median (one to ten), a round 0.81 s; asking the guest took
      0.57 s at the median for a request of 2.6 MB, of which 0.34 s was the guest's work. The
      card was never brought up again.
    - Not run beside it this time: the watcher of the node's pool, so there is no comparison
      with the blocks proposers took.
  - **Bidding from there, unpaid, since 2026-11-24 18:30 UTC** (`evm/builder/feed`, run here as a
    user service; records by the hour in `/data/eth/shadow/gce-live/`). The first hour, 300
    slots from block 26486824: 1,121 blocks built and 1,088 sent to the four relays, every one
    sent judged valid by the node here and its signature good. Of 3,468 answers from relays,
    3,465 were 200 or 202 and three were none: a connection reset, a post whose first timer
    ran out (a segment lost) and a connection that had not opened in the 1.5 s allowed. No
    refusal. Two bids were answered after their slot had begun, the later by 0.03 s. Four
    rounds a slot at the median, a round 1.64 s. The bids are in the relays' public lists under
    the guest's key (`/relay/v1/data/bidtraces/builder_blocks_received?builder_pubkey=`).
    - **Where the round's time went there: a new connection to each relay for each block.**
      By the guest's console a post took 0.25 s to one relay, 0.45 to 0.5 s to three and 0.7 s
      to four, nearly in proportion: it is the handshake's arithmetic, on one core that is
      slower there, more than the round trips.
    - **Connections to relays are now kept between blocks** (`Outbound.Line`, `Call.onLine`,
      `again`; `Machine.State.lines`). On this machine a post to the stand-in went from 46 ms
      to 6 ms at the median. The stand-in relay keeps its connections as a relay does, and can
      be told to end them in two ways (`--keep-for N`: closed after N answers with no word of
      it; `--deaf-after N`: the next request taken and the connection closed with no answer):
      with the first, 41 blocks of 41 were taken, 14 on new connections; with the second, 37
      of 37, the guest posting again on a new connection each time it was left without an
      answer (before that was written, 8 of 34 went unanswered). From this machine each of the
      four relays kept a connection with nothing on it for 50 s (Aestus), 75 s (Ultrasound) or
      more than 200 s (Flashbots, Titan), and a slot is 12.
    - 300 slots on it here against the stand-in ending a connection after every 40 answers
      (blocks 26486933 to 26487232; image `bfd47e1d…e0629dde`, the stand-in's
      `85087c4a…d9fbf17c`; `/data/eth/shadow/keep300/`): 299 slots with a block sent (the
      first begun too late), 2,041 blocks sent, all valid, the same at the stand-in and
      signed, none late, every post answered 200; 52 on new connections and 1,989 on kept
      ones, so 51 connections were ended by the stand-in and given up in good order, which is
      more than the 32 the machine can hold at once. A post took 6 ms at the median and 82 at
      the most; seven rounds a slot, a round 0.75 s. `run-fixtures tdx --limits --key` and
      `check-secret-code tdx` pass on the image.
    - **On Compute Engine with it** (from 19:58 UTC that day, a new machine with a new key):
      `run-fixtures tdx --at ADDRESS --key` passes; in the first twelve slots of bids every
      block went on a kept connection after the first, a post to the four relays took 88 ms
      at the median where it had taken 0.5 to 0.7 s, a round 1.22 s where it had taken 1.64,
      and five fitted a slot. The connections last from slot to slot.
    - `scripts/gce-check BOOTX64.EFI QUOTE KEY CHALLENGE` now also says whether the quote is
      of that machine's answer that its key for bids is KEY (the report data is SHA-256 of
      the challenge and question, and SHA-256 of the key). For the guest running there, with
      the image's file here, all four hold; with the key of the guest before it, the fourth
      fails. So from a bid in a relay's public list to the program that signed it there is
      now a check for every step, on files anyone can have.
    - **Its first whole hour there** (19:58 to 20:58 UTC, 300 slots from block 26487261;
      `/data/eth/shadow/gce-live/20261124-195834.jsonl`): 1,540 blocks built, 1,490 sent, all
      judged valid here and signed; 4,839 of 4,840 answers from relays 200 or 202, one post
      unanswered in the time allowed, none refused; no bid answered after its slot began, the
      last of a slot 0.78 s before it at the median; five rounds a slot, a round 1.15 s. By
      the guest's console: a request (1.5 MB at the median) 151 ms in coming, 359 for one in
      ten; a block 453 ms to build, 765 for one in ten; a post 74 ms, 141 for one in ten;
      4,840 posts on kept connections and 6 on new ones.
    - `REPORT.md` is the account of all this for someone outside. `docs/live/` holds the
      running guest's key, the quote of it and the command that checks them, written by
      `scripts/gce-live` whenever the guest is started again (it runs `gce-check` on what it
      wrote). **A page checks the quote in a browser**: `docs/live.html`, at
      <https://posix4e.github.io/cluck/live.html>, with `docs/live.js` and the demo's own
      `verify.js`: the seven steps up to Intel's root, that the quote is of the answer naming
      that key, that RTMR1 is the one the record gives for the image, that RTMR2 and RTMR3 are
      nothing. `evm/demo/test-live.mjs` runs the same under node on the files served, and on
      seven wrong ones (another key, challenge or RTMR1; a changed or shortened quote; a date
      past the certificates), each refused. The page was looked at in a headless browser from
      a local copy of the site, 900 and 390 points wide, and then as GitHub serves it:
      ten checks, all holding, nothing on the console. It says what it does not show: it
      takes the image's RTMR1 from the record, does not check Google's statement, and comes
      from the same site as its files.
      Three relays answer for the key's bids (Flashbots, Ultrasound, Aestus); Titan's list
      answered 408.
    - **1,000 slots on this image** (the stand-in's twin of it, `85087c4a…`; 2026-11-24 21:09 to
      2026-11-25 00:29 UTC, blocks 26487615 to 26488614, in TDX on this machine against the
      stand-in relay, `builder/shadow --guest-sends --rebid --ready 0.7 --finishing 0.25
      --relay-wait 1500 --slots 1000`, record in `/data/eth/shadow/gate1000j`). 999 slots with
      a block sent; the first was joined 10.2 s in and its block was not sent. 7,175 rounds:
      7,017 sent, each judged valid by the node, the same at the stand-in as here, and signed;
      153 kept back by the guest for paying no more than one it had sent; 5 stopped at a
      witness that fell short (status 6). No answer from the stand-in other than 200, none
      missing, no block ready after its slot began. 7,016 of the 7,017 posts went on the
      connection kept from the post before. Eight rounds a slot at the median, a round 0.73 s
      (0.30 s the guest's own work at the median, 0.59 s the host's wait for it); the last
      block of a slot ready 0.97 s before it at the median, 0.74 s at the 10th centile.
  - **The image built twice is the same file** (2026-11-24). The repository copied to another
    directory, its own build products and Jaune's removed, and `scripts/build-efi tdx evm-os`
    run there: three minutes, and the same SHA-256 as the image built in place
    (`bfd47e1d…e0629dde`). So the file does not depend on where it is built or on what was
    built before. mathlib's modules were the ones fetched ready-made in both.
  - **And the same file on a machine of GitHub's** (2026-11-24, 23:15 UTC, run 45508371373 of
    `.github/workflows/image.yml`). The workflow reads the commit and the SHA-256 from
    `docs/live/builder.json`, builds the image from that commit on `ubuntu-24.04` as GitHub
    provides it (this machine is Ubuntu 26.04), and requires the file to have that SHA-256
    and `scripts/gce-check` to pass on it with the running guest's quote, key and challenge.
    Both held: `bfd47e1d…e0629dde`, 4,898,304 bytes, and all four questions. The build took
    five and a half minutes there. It runs again when `docs/live/` changes and by hand; its
    first run failed before building, at fetching a commit named by seven characters.
    Not shown: the same with compilers or mathlib modules built from source. Both machines
    downloaded the same release of Lean, whose own clang and linker do all the compiling,
    and the same modules from mathlib's cache.
  - **What Intel says of the platform is now asked** (2026-11-24). `scripts/tdx-standing QUOTE`
    fetches Intel's levels for the processor family in the quote's platform certificate, its
    identity for the TD quoting enclave, and the two lists of revoked certificates; checks
    Intel's signatures on them (by a certificate named "Intel SGX TCB Signing" directly under the
    root key that `evm/demo/verify.js` holds) and their dates; has openssl check the platform's
    certificate chain against the lists; and places the platform, its TDX module and the quoting
    enclave among the levels by the rule in Intel's API documentation ("Get TDX TCB Info V4").
    `scripts/gce-check` runs it as its second question, so it now asks five.
    - The guest on Google Cloud (family 00806f050000, microcode count 10, TDX module 1.15,
      quoting enclave 6): all three "UpToDate", nothing withdrawn. A quote from this machine
      (family b0c06f000000, TDX module 1.12, quoting enclave 8): the same.
    - `verify/test-tdx-standing`, in CI: Intel's answers of that day kept in
      `verify/vectors/intel/` with the guest's quote, and 21 ways of making one thing wrong,
      each of which has to fail at its own line or lower its own standing: an answer altered,
      signed by nobody, by the platform's certificate, by a certificate made up; out of date
      either way; a list missing, swapped or altered; older microcode, module, enclave; a
      module or enclave somebody else signed. The first writing of the rule compared the
      module's version with the platform's levels, which Intel's rule does not; a case holds
      that now.
    - Not done: a comparison with Intel's own verification library, which is not installed
      here. Not possible here: a test with a certificate Intel has really revoked. Not in the
      page: a browser cannot ask Intel (the page says so). "Up to date" is Intel's word on the
      day asked, and the answers are good for thirty days.
  - **The guest there began again by itself at one request for a quote in ten; the firmware's
    clock was what set it off, and the image now stops it for the call** (found 2026-11-25
    02:00 UTC on the image `bfd47e1d…e0629dde`, started 19:57 UTC the day before; the trials
    02:10 to 03:20).
    - What was seen. The feed's hourly records of the guest's keys did not agree with each
      other. The guest's console (the last megabyte Google keeps) twice shows "request of 1029
      bytes", which is a request for a quote, with no line after it and then the firmware
      starting the image. Google's log of the instance has a start at 22:58:02, 23:58:36 and
      01:59:00 UTC, and no operation on the instance by anybody since it was made. Twelve other
      requests for a quote in those hours were answered.
    - What it did. A guest draws its keys when it starts. Bids went out under
      `0x94ab682b…` from 19:58 to 22:58 UTC, `0xb2423801…` to 23:58, `0x820f042a…` to 01:59 and
      `0x999e5d1e…` since, and `docs/live` named the first until this was found: for three hours
      the bids at the relays were under keys the page did not name. There is no quote of the
      second key (the guest ended making it); the third's is in the feed's record of 00:58.
      Bidding went on through each start, some slots later: the feed makes its connection again.
      The feed's line for an hour said "guest replaced 0 times" each time, because the guest
      was lost while its keys were being asked for, before any slot.
    - Done at once. The feed asked for both quotes every hour; it now asks once for each start
      of the guest and keeps what it has while the keys are the same (`quoted_before` in
      `builder/shadow`), asks all of it again when the connection was lost while it asked (one
      record no longer holds keys of two starts), and says after each hour, and notes in
      `BEGAN-AGAIN`, when the guest's key is not the one `docs/live` names (`builder/feed`).
      `scripts/gce-live` takes the commit an image was built from, and `docs/live` was written
      again for the start of 01:59, with the image as GitHub's machine built it.
    - The trials, on a second trust domain of the same kind (`silo-quote-test`, in a network
      of its own, `silo-test2`, since the guest's address is fixed), asked for quotes one after
      another from here:
      - As the image was: 4 of 30, 6 of 40, 7 of 60 requests ended the guest. Marks printed
        around the call (in C, in a copy of the tree) showed where: the call to the host
        (TDG.VP.VMCALL, GetQuote) is made and never returns.
      - Not what is asked: the same report asked again was sometimes quoted and sometimes
        ended the guest. Not how it is asked: with the buffer of 8 KB, zeroed, and the
        registers shown that Linux shows, 6 of 40.
      - Not interrupts being taken: with them off around the call, 4 of 40. Not the other
        processors, which sit in the firmware: with one processor, 8 of 100. Not what the
        guest had just done: with a tenth of a second of nothing before the call, 8 of 100.
        Not where in the firmware's 10 ms the call begins: begun just after a tick, 8 of 100.
      - Not Google's machines as such: Ubuntu 24.04 (Linux 7.0) in a trust domain of the same
        kind got 150 quotes of 150 through the same call, and 200 of 200 with all four
        processors busy. There the call returns with the quote made, after some 40 ms: the
        host does the work before it returns.
      - **With the firmware's clock stopped for the call: 300 of 300**, and then, on the image
        built as it is to run, 768 requests for a quote and no start. Firmware keeps a timer
        interrupt going every 10 ms for as long as its boot services are there, which a guest
        that has left the firmware behind, as Linux has, does not have.
    - What is not known: why a timer interrupt of the firmware's coming due during those 40 ms
      ends a trust domain on Google's host about one time in ten. It is somebody else's
      program on the far side of the call, and nothing here can look into it.
    - The change: `silo_efi_quote_ask` (`boot/efi/platform.c`) finds the firmware's timer
      protocol, sets its period to nothing before the call and back after.
      `scripts/run-fixtures … --quotes N` asks N times over and fails if a quote does not come
      or the key changes.
    - Seen once in those 768 and not explained: an answer of 8,005 bytes that had not arrived
      after 60 s, the guest having made the quote and gone on to answer what came next.
    - **The clock is now stopped once, when the image starts, and stays stopped** (2026-11-25,
      `stop_clock`; on Compute Engine from the image of 12:47 UTC that day). That
      also keeps the firmware's handler from running a hundred times a second under the
      program. Nothing was found to want it: the OS's `scripts/test-efi tdx`, the hosted
      tests, `run-fixtures tdx --limits --key --quotes 100`, `--spec`, `check-secret-code`,
      `run-ask`, all in TDX here; and on a trust domain on Compute Engine the fixtures, the
      key and a bid, and 400 quotes one after another under one key.
    - **1,000 slots on that image here, and two of them with no block sent** (2026-11-25 04:46
      to 08:06 UTC, blocks 26489898 on, the twin that knows the stand-in;
      `/data/eth/shadow/gate1000l`). 998 slots with a block sent; 6,741 blocks built, 6,627
      sent, all judged valid and the same at the stand-in, 111 kept for paying no more, three
      ended by the guest as too late; the guest never replaced, every post but the first on a
      kept connection. Seven rounds a slot, 0.78 s a round, the last block of a slot 0.85 s
      before it at the median. The two slots (15730694 and 15730695, 07:39 UTC) were in three
      minutes when the pool was full: see "When the pool fills" below.
    - **When the pool fills, the builder falls behind** (found 2026-11-25, 07:37 to 07:40 UTC,
      in that run and on Compute Engine at once). For three minutes the node had 400 or more
      transactions pending that could go in, which is as many as the feeder proposes. Every
      round then carried all of them: requests of 6 to 9 MB, proofs of 800 accounts, blocks of
      30 million gas. Here a round took 5 to 10 s where it takes 0.8 s: 3.4 s of the feeder's
      gathering (0.5 s tracing, 2.9 s proofs) and 2 s of the guest's. On Compute Engine it took
      6.5 to 12.7 s, and **five slots in a row went by with nothing sent** (15730694 to
      15730698); here two. One round a slot, where there are seven. What was found, with the
      requests the feeder keeps when a round is slow (`gate1000l/slow/`, put again to
      `evm-serve-min`, the service as a process on the guest's own runtime, and sampled with a
      few lines of Python around `ptrace`, there being no profiler here that runs without root):
      - **One call to the point evaluation of EIP-4844 (precompile 0x0a) cost the guest 3.3 s.**
        It is Jaune's, a pairing on BLS12-381 over whole numbers of any size, and 57% of a
        build that took 5.8 s. The same build took 2.4 s on Lean's own runtime, whose big
        numbers are GMP's. The slots with nothing sent were the ones whose pool held such a
        transaction. The BLS12-381 operations of EIP-2537 (0x0b to 0x11) are the same
        arithmetic and were not measured. bn254's, written here for the purpose, is 4 ms a
        pairing.
      - **Putting the transactions in order by tip was 42% of an ordinary full build**: 0.8 s
        of 1.9 s for 400 transactions, against 8% for running them. `Build.byTip` worked out
        the front of every signer's queue from every pair of waiting transactions, anew for
        each transaction taken.
        **Mended** (2026-11-25): it counts once, for each transaction, how many of its
        signer's others go before it, and takes fronts from that. Four of the kept requests
        put to `evm-serve-min` before and after gave the same answers byte for byte, in 1.18 s
        for 1.73, 1.07 for 1.94, 0.79 for 1.39, and 5.00 for 5.80 (the one with the point
        evaluation). `build-test` holds it to the old definition on nine made-up lists (862
        checks). The images with it: `evm-os` `e3faec94…a08da33c` (4,004,864 bytes), the
        twin `a5e5ba1c…`, `evm-os-spec` `0c7e20f5…`; in TDX here `run-fixtures tdx --limits
        --key --quotes 30`, `--spec`, `check-secret-code` and `run-ask` pass. **On Compute
        Engine since 2026-11-25 12:47 UTC** (`evm-os` `e3faec94…`, key `0x894ed5e6…`,
        `docs/live`): there `run-fixtures tdx --at … --key --quotes 50` passed before the
        feed was started again, four minutes after it was stopped.
        **1,000 slots on the twin of that image** (2026-11-25 08:36 to 11:56 UTC, blocks
        26491041 on, `/data/eth/shadow/gate1000m`, with the feeder's limit on rounds): 999
        slots with a block sent, the one without being the first, which the run joined 1.3 s
        before it. 7,189 blocks built, 7,039 sent, all judged valid and the same at the
        stand-in; 143 kept for paying no more; in seven rounds the witness fell short and
        the next round mended it; none ended too late, the guest never replaced, every post
        but the first on a kept connection. Eight rounds a slot, 0.72 s a round, the guest's
        own work 0.33 s at the median; the last block of a slot 0.87 s before it at the
        median. The pool held 300 or more in 40 of the slots and 400 in twelve (09:01,
        10:44, 10:50 and 10:53 UTC), and every one of those had a block sent; the guest took
        0.96 s over the last round of such a slot at the median and 1.41 s at most, where
        the image before took two. In four of the twelve the first round was the only one
        (next point but one).
        What the count of 1,000 leaves out: **1,003 slots went by.** Three (15731099,
        15731490, 15731831) came after a slot with no block, and the feeder builds once for
        each new head, for the slot after it. When that slot's proposer does not propose,
        nothing is built for the next one on the same parent. That is so of every run and
        every live hour recorded here; it was not counted before. Mended in the feeder the
        same day (next point).
        One slot in five had its last block ready more than 2 s before it (199 of 999).
      - **Three things the feeder did between rounds and at empty slots, mended**
        (`builder/shadow`, 2026-11-25 12:12 UTC; the feed on Compute Engine has it from its
        next hourly run). All three are the untrusted side's; the image is the same.
        *A second round after a slow first.* Whether another round fits was judged by what
        the round before had taken, gathering and all. A head's first round proves every
        account anew, 2 to 4 s with a full pool, and later rounds only what is new, a third
        of a second, so after a full pool's first round there was often no second. Now the
        gathering of the round after a head's first is taken from later rounds (the middle
        one of the last three, and half again). And the last round is begun as late as it
        can be when there is time for fewer than 2.3 rounds, where it was 2: a round outgrew
        the one before by a sixth one time in ten, and then no last round fitted.
        *Nothing waited for between rounds.* After each block the node's judgement of it
        and the check of its signature were waited for, a third of a second, before the
        next round began. They are now done behind the next round, in order, and waited for
        when the slot's rounds are over. A block the node could not be asked about stands
        in the record as "unchecked".
        *The slot after an empty one.* A slot four seconds old with no block is taken to
        have none, and the slot after it is built for on the same parent, with the
        withdrawals the beacon node expects for that slot (they differ across an epoch's
        end). A block that comes later all the same is a new head like any other.
        Tried here in TDX against the stand-in, the twin of the image above. 40 slots
        (`next1`): all with a block sent, 327 blocks all valid, nine rounds a slot for
        eight, 0.01 s between rounds for 0.33, and no slot's last block more than 1.43 s
        before it, three slots with 400 pending among them (three rounds each). Then 50
        records with slots taken for empty 7.5 s before they began, there being no way to
        make one empty (`SHADOW_EMPTY_AFTER=-7.5`, `next2`): 115 blocks built for the slot
        after on the old parent, all judged valid by reth's validator and signed, beside
        230 ordinary ones. `scripts/round-check` holds the rules (34 cases).
        **Not shown:** a relay taking a block built after a slot that was really empty,
        which is what says the withdrawals and the randao were the right ones.
        On Compute Engine from the feed's run of 12:28 UTC: seven rounds a slot for five,
        the last bid 0.76 s before the slot at the median for 0.83, in its first 51 slots.
        And **the first slot it took for empty was not** (15732160): the block came later
        than four seconds, the beacon node had it before the execution node called it the
        newest, and in between a block was built on the old parent with the new block's
        randao. Two relays refused it ("incorrect prev_randao"), rightly. Mended at 12:45
        UTC: nothing is built on a parent once the beacon node has a block after it, and
        what a later slot fixes is asked of the state at the parent's own slot and not of
        the head. 30 more records here with slots pretended empty (`next3`): 83 such
        blocks, all valid, randao and withdrawals as the chain's next block had them in all
        15 that could be compared. A block that comes later than four seconds and after
        the round has begun can still cost one refused bid.
        The second time (15732348, 13:10 UTC, on the image above): again a block that came
        late, and one round was built on the old parent before the beacon node had it.
        This time with the old parent's own randao and the withdrawals for the later slot,
        and Flashbots, Aestus and Titan each answered 200, which is a relay having run the
        block. So relays take a block built two slots on from its parent with these inputs.
        **A slot that stayed empty came at 13:34 UTC** (15732467; the beacon chain has no
        block there). Three rounds were built for 15732468 on the block before, ready 6.1 s,
        4.4 s and 0.6 s before the slot. All four relays answered 200 to the first two, and
        to the third Aestus and Titan 200, Flashbots and Ultrasound that it was below their
        floor. The block the chain has at 15732468 is on the same parent with the same
        number (26492523). So a relay does take a block built after a slot that was empty.
        **And blocks that come late are common here, at the start of an epoch above all.**
        Of 5,981 heads in two days of the feed's logs, 205 were first built on more than
        four seconds into their slot, and 181 of those were an epoch's first block, of which
        there were 187; 95 more than five seconds, 47 more than six, 16 more than seven.
        With the wait at four seconds a block on the old parent was begun for most of them,
        and where the late block arrived during that round it was sent: in the feed's runs
        of 12:48 and 13:47 UTC five such bids, at the first slot of five epochs, to which
        Aestus said "unknown parent hash" (it had the late block), Flashbots and Ultrasound
        that the bid was below their floor, and Titan 200. No harm done and no use to
        anybody. Changed at 14:47 UTC: the wait is seven seconds, and the beacon node is
        asked once more for a later block when a round's gathering is done, just before the
        guest is asked; if there is one the round ends there, "skipped" in the record. The
        feed has it from 15:07 UTC, when it was started again (below). `scripts/round-check`
        has the new number. **Not run:** the second question to the beacon node, other than
        by the feed from then on.
        Where an epoch's first block loses its time, measured on four of them from the
        beacon node's events and by asking both nodes every 50 ms (15:12 UTC): the block
        reaches the beacon node about 2 s into the slot, as others do; the beacon node calls
        it the head at 1.8 to 3.7 s; its HTTP API then answers nothing for 1.6 to 1.8 s and
        still names the old head when it does; and reth's newest block changes at 4.8 s, 2.3
        s after the beacon node's head. For other blocks the two are 0.4 s apart at most. So
        it is this machine's beacon node (Lighthouse as it comes, no settings changed) at
        the turn of an epoch, not the network. Left as it is: the slot after an epoch's
        first gets its first round two seconds later than it could, and still five or six
        rounds. A feeder that built on the beacon node's head, asking reth for state at a
        block it has run and not yet been told is the newest, would have those two seconds
        back; not tried.
        One case goes the other way and is left as it is. At 15732480 a block came late,
        this machine's node took it for the head, and the chain then dropped it: the block
        at 15732481 is on the one before (26492535). The bid built on the old parent four
        seconds in was the right one, and the later rounds, on the late block, were not. A
        builder that wanted both would build on both parents; this one follows its node.
        **The feed stopped itself at 15:04 UTC, over one relay's 503s, and was started again
        at 15:07 with a different rule.** Ultrasound's relay (`relay-builders-
        us.ultrasound.money`) answered "503 Service Temporarily Unavailable", a page of
        nginx's, to every post of three separate stretches of about a minute: 13:20 (16
        answers), 14:57 (25) and 15:03 (19). Before and after each it answered 200 and 202
        as ever, there had been none in the twenty hours before, and the other three relays
        answered as ever throughout. Its public list has other builders' bids for those
        slots (2,099 from 27 builders for 15732885), so it was serving; what it had against
        these posts is not known. Nothing in the rate fits: five to seven posts a slot
        before each stretch, and other builders are listed with some eighty a slot. The feed
        counted a 503 as a refusal, and at 39 of 659 answers stopped all four, as it was
        written to. Fifteen slots went by without a bid. Changed (`builder/shadow`,
        `builder/feed`): an answer of 500 or more is a relay saying it cannot serve; that
        relay is left alone for ten minutes, twice as long each time it says so again, at
        most eighty, and the blocks go to the others; the feed no longer counts it a
        refusal, and still stops for refusals proper (400s) above one answer in twenty.
        `scripts/round-check` holds the rule (40 cases). **Not run:** a relay answering 503
        since; the rule has only its test. **Not known:** whether Ultrasound limits builders
        it does not know; nobody there was asked.
        **The rule then ran once, as written** (16:08 UTC, the feed's log
        `20261125-160658.jsonl`). Ultrasound answered 503 to the first block for slot
        15733240. The slot's second block and those of the next 49 slots went to the other
        three relays, and the records say which relay was left alone. 49 of those 50 slots
        had a bid; the one without (15733241) was the guest finding a proof short and the
        mended block coming too late to send, which has nothing to do with relays. From
        slot 15733290, ten minutes after, Ultrasound was posted to again and answered 200
        or 202 to every post since (646 by 16:52). One 503 and one rest; the doubling has
        only its test.
        **Twice more in the hour from 17:12 UTC** (`20261125-171250.jsonl`), and not only
        Ultrasound. Titan gave no answer in the time allowed to one block for slot
        15733569 and 503 with nothing in its body to the next slot's, was left alone for
        slots 15733571 to 15733620 and has answered 200 to every post since. Ultrasound
        answered 503 (its web server's page, as before) to the first block for slot
        15733716, was left alone to 15733764, and has answered 200 or 202 since. In each
        of the two rests 49 of the 50 slots had a bid at the other relays, and the fiftieth
        was a proposer no relay held a registration for. Three rests in all, each after
        one 503, each ten minutes: a relay saying it again when next asked has not
        happened.
      - Recovering signers is 30% of what is left, and three fifths of that is one inverse
        modulo the curve's order by Euclid's algorithm on whole numbers (Jaune's
        `FinField.inv`), about 0.35 ms a signature. Not changed.
      - **What the feeder does about it** (`builder/shadow`, 2026-11-25; the feed on Compute
        Engine has it from its run of 08:28 UTC). A round is given no more transactions than
        fit in its time, best paying first: the first round for a head half the time there is,
        when that is three seconds or more, so that a bid is out early; each later round what
        is left, and never fewer than the round before with 25 more. What a transaction costs,
        in gathering and in the guest, is learned from the rounds (the middle one of the last
        three; for a later round, what the guest took over this head's round before). And a
        transaction that reaches precompile 0x0a to 0x11 is not proposed (`SHADOW_SLOW=none`
        proposes it). `scripts/round-check`, in CI, tests the arithmetic. Twice 25 slots here
        in TDX against the stand-in, the second with both costs said to be 40 ms: every slot
        with a block but one that fell while `bid-verify` was being rebuilt under it, 348
        blocks sent and all valid, seven and eight rounds a slot, 0.73 s a round, as before;
        the limit left out two to seven of the least paying in seven last rounds and 35 in
        one, and one transaction was left out for a slow precompile.
        The first trial of the change failed outright (a name used twice; every round raised
        an error), in a copy the feed did not run.
        **A full pool with the limit** came at 09:01 UTC the same day: 400 pending in five of
        six slots running (15731102 to 15731107), 300 or more in twelve of that hour's on
        Compute Engine and thirteen of the run's here. Every one of them had a block sent,
        there and here, where the same pool an hour and a half before had cost five slots in
        a row. On Compute Engine the first block of such a slot was at the relays 3.4 to 6.7 s
        before the slot, with 143 to 377 transactions in it, and the last carried 228 to 400.
        What it did not do: in three of those twelve slots there (15731104, 15731107,
        15731111) and one here, the first round was the only one, its block ready five
        seconds before the slot. The feeder judged a second round by what the first had cost,
        4.5 to 5.5 s, most of it proofs that a second round does not fetch again.
      - **A limit inside a transaction, in the guest** (2026-11-25; on Compute Engine from the
        image of 17:09 UTC that day). It is wider than the two kinds of contract above. `precompile-time`
        puts each precompiled contract's worst input to the engine's host on the guest's
        runtime: a transaction of all the gas one may have (2^24) spent on nothing but
        recovering signers takes 4.0 s, on bn254 additions 4.0 s, on powers of 32-byte
        numbers 3.4 s, on SHA-256 1.7 s, on BLS12-381 16 to 41 s; the contract that hands
        its input back took 33 ms over a megabyte, by way of a list (6 s a transaction).
        Now: `Bridge.work` says what a call costs in microseconds, from those measurements
        rounded up; a block built against a clock (a bid that allows a time) gives each
        transaction 250 ms of it (`Build.txWork`); a call there is no work left for fails
        without being run, and the transaction is left out. The contract that hands its
        input back is the engine's own (0 ms). A block being judged has no limit, and a
        request with no time allowed is answered as before.
        Tried: `fast-op-test` (the calls that fit are run, the next fails, the world is
        marked), `bn254-test` (the engine's own copy against Jaune's, 40 inputs),
        `build-test`'s 862 checks; and 40 requests the feeders kept for being slow, put to
        `evm-serve-min` before and after: 27 answered the same byte for byte, 13 with one
        or two transactions fewer in 0.4 to 1.05 s where they had taken 1.4 to 8.8 s.
        The images with it: `evm-os` `93068517…b31e1372` (4,014,080 bytes), the twin
        `d5c20a59…`, `evm-os-spec` `643acf73…`; in TDX here `run-fixtures tdx --limits
        --key --quotes 30`, `--spec`, `check-secret-code` and `run-ask` pass, and hosted
        `stateless-test`, `evm-test`, `trie-test`, `fast-word-test`.
        Not done: work outside those contracts is not counted (gas bounds it, less
        closely, and it was not measured); the feeder is not told which transactions were
        left out for this, so each costs its quarter second again every round; the four
        BLS12-381 contracts that were not measured are guessed above those that were.
        **1,000 slots' worth on the twin of that image, with the feeder's own filter
        off** (2026-11-25 13:45 to 17:02 UTC, blocks 26492580 to 26493564,
        `/data/eth/shadow/gate1000n`, `SHADOW_SLOW=none`, so that transactions reaching the
        slow contracts were proposed and the guest's limit was what stood in the way). 987
        slots went by and the feeder built 1,000 times: 13 slots twice, since this run still
        waited four seconds before taking a slot for empty and their blocks came later than
        that. 8,271 blocks built, 8,133 sent, all judged valid and the same at the stand-in;
        136 kept for paying no more than one sent; none ended after its slot began; every
        post on a kept connection. Nine rounds a slot, 0.79 s a round, the last block of a
        slot 0.79 s before it at the median and 0.51 s at the least.
        **The guest's longest round was 1.38 s of 8,296** (its own count, from its serial
        line), 73 over a second; the feeder kept no request for taking two seconds, where
        the last run with no filter anywhere (`gate1000l`) kept seventeen. The pool was full far more than in
        any run before: 300 or more pending in 116 of the feeder's builds and 400 in 67.
        The feed on Compute Engine, on the same node's pool with its filter on, left out 32
        transactions in 29 of these slots for reaching those contracts; this run proposed
        the like and nothing took long. How many the guest's limit left out is not counted:
        the guest does not say.
        Two slots had no block that could have been used. In 15733241 (400 pending) the
        witness fell short of a transaction after 4.8 s of gathering, and the mended round
        had 0.3 s left: an empty block, which the guest does not send. The guest on Compute
        Engine lost the same slot the same way. In 15733394 the head came 8.9 s into its
        slot (and the one before it 9.1 s into its own: this machine's nodes, with two
        feeders asking them), one round fitted, the guest had 0.19 s of it and built an
        empty block. A block had been sent for that slot five seconds earlier, on the old
        parent, of no use. Both are the feeder's time and not the guest's; a first round
        that was given less to gather would have left the second something.
        Two slots were empty in truth (15733082 and 15733403): a block was sent for the
        slot after each.
        One slot in eight had its last block ready more than 2 s before it (127 of 998).
        **On Compute Engine since 2026-11-25 17:09 UTC** (`evm-os` `93068517…b31e1372`,
        key `0xad9525cc…`, `docs/live`). The feed was stopped at 17:05:41 and started again
        at 17:12:50: 36 slots without a bid. Before it was started, `run-fixtures tdx --at …
        --key --quotes 50` against the new guest: the fixtures, the key and a bid as they
        should be, and of the quotes five, after which the sixth request's connection was
        not made in the ten seconds the test allows. The guest's console has the five and
        no request after them; it had not started again, and the same test run a minute and
        a half later passed whole, fifty quotes under the same key. **Not explained**, and
        the second thing of its kind seen around quotes (the first: an answer that had not
        arrived after 60 s, above). Whether the guest or the way to it was deaf for those
        seconds is not known; nothing was looking at the wire.
        Looked for and not found again, on a second trust domain with the same image
        (`silo-quote-test`, 17:16 to 17:24 UTC, then deleted): 300 connections asking for
        the key and 100 for quotes; the same test eight times over (some 900 connections);
        and three fresh starts, each with the test and 200 more quote connections as soon as
        the port answered. About 2,300 connections, every one made, from 2,300 different
        local ports. What the code says could do it and was not shown to: TCP's table holds
        32 connections and a SYN that finds it full is dropped without a word
        (`Tcp.listen`), and one that finds its own address and port still in the table from
        a connection not yet forgotten is answered with that connection's ACK or not at all
        (`Endpoint.receive`). Neither should arise from one client making one connection
        at a time, and the test's ports do not repeat. The guest does not say how full its
        table is; if this is seen again, that is the first thing to have it say.
      - Not done: BLS12-381 written for the purpose, so that those transactions can go in;
        sending only what is new each round, where now every round sends and the guest
        recovers and proves everything again.
    - GitHub's machine built the two images since to the same files too (runs 45617452239 of
      `image.yml`, for `e3faec94…` at commit af9f94d, and 45662445514, for `93068517…` at
      46a5cfe, both 2026-11-25), and `gce-check` passed there on each running guest's quote.
    - Not done: `docs/live` is still written by hand after a start. Google logs every quote a
      guest asks for in the project's own log (`tdxLaunchAttestationReportEvent`), which is
      where the times above are from.
  - **A door for people who are not the feeder** (`evm/builder/door`, 2026-11-25): open to the
    public since 18:41 UTC that day (further down). It listens for HTTP and passes on to the guest's port the
    guest's two keys asked for with a report and quoted (`/key` the sealing key, `/builder`
    the key for bids; a quote made at most once a minute for all comers, or for a caller's own
    challenge a few times a minute) and sealed transactions (`POST /sealed`), with limits on
    size and on how many a minute. Nothing else reaches the guest.
    - `scripts/door-check`, in CI: 52 cases against a stand-in for the guest's port, among them
      every other kind of request the guest knows, each of which must be refused without the
      guest hearing of it.
    - Tried against a guest in a trust domain on Compute Engine, from here: both keys came
      with quotes of them (`scripts/gce-check` held on the one for bids, against the image),
      a made-up sealed message was answered "does not open" by the guest, a request to build
      was refused by the door.
    - What it would give once it runs somewhere: anyone can ask for a quote no older than
      they like (they could not until the door opened on 2026-11-25), a page could show the guest's key as it is
      and not as a file says it was, and strangers can hand in sealed transactions.
    - **The page that uses it** (written first and published later the same day, below;
      `evm/demo/send.html`, with
      `send.js`, `seal.js` and `verify.js`): it asks the door for the sealing key with random
      bytes of its own, takes the key only if the quote holds, is of that key and that
      asking, and is of the program `docs/live` names on the firmware of the quote kept
      there; seals a pasted signed transaction with a last slot up to an hour on; hands it in.
      `demo/test-send.mjs`, in CI, runs that on answers kept from a real guest
      (`verify/vectors/door/`) and refuses twelve wrong ones; run against a door in front of
      a guest on Compute Engine it had a sealed message kept by the guest, and one sealed to
      another key answered "does not open". Looked at in a headless Chrome (2026-11-25, by
      hand, nothing kept in CI), wide and at a phone's width, light and dark, with the kept
      record and a stand-in door that gives the kept answer for everybody: the eleven checks
      held and a sealed message of the right length reached the stand-in; with a record
      naming another program the page said which check fails and sent nothing; with no door
      named it said the door is not open. For that the page takes a door on
      `http://127.0.0.1` or `localhost` as well as one over HTTPS. Not seen in a browser:
      a quote made for the page's own asking (the stand-in can make none), Firefox, Safari.
    - **A sealed transaction is kept an hour at most** (2026-11-25, `Seal.farthest`; in the
      same image as the clock, on Compute Engine from 12:47 UTC that day): one whose last slot is more than
      300 on from the slot a block is asked for is dropped when the block is asked for, as one
      whose time is up is. Until this a transaction that could never go in held one of the 64
      places for as long as its sender had written. Three checks in `build-test`.
    - **The button that adds a payment to the proposer is written; no block has been built
      with it** (2026-11-25; `builder/press DIR KEY.pem ETH [SLOTS]`, `builder/shadow
      --button`, `builder/feed ADDRESS DIR --button KEY.pem`). A press is a line in a file
      beside the feed's records: so much more (0.01 ETH at most) on every bid of the next
      few slots (5 unless said, 300 at most) until one is taken. The feed signs the payment
      `--top-up` always made, for those slots only, and only while the wallet's count of
      transactions is what it was at the press, so a press pays once and the feed goes on
      afterwards. Presses the wallet has paid for or may yet pay for come to 0.05 ETH in 24
      hours at most; one whose slots went by unpaid costs nothing and is not counted.
      `scripts/press-check`, in CI: 34 cases of that rule with a wallet made for the test
      and no node (what a press must say, that it pays once, that a file written by hand
      gets no further than the limits). It is for a person to press: nothing here does.
      **Tried here against the stand-in** (2026-11-25 08:31 UTC, 16 slots in TDX on the image
      `a5e5ba1c…`, `--button` with the test wallet's key; nothing left this machine): a press
      of 0.01 ETH for three slots, made while the fifth slot was being built. Every block of
      those three slots but the round under way at the press carried the payment and was
      worth 0.0101 to 0.0135 ETH where the slots around were worth 0.001 to 0.005; all 120
      blocks sent were judged valid and were the same at the stand-in; no slot before or
      after carried one. Nothing took a block, so nothing was paid, and afterwards the
      button said nothing was armed and nothing spoken for. The stand-in's copies of those
      blocks, which hold the signed payments, were removed.
      **Tried again as the feed now runs, and mended** (2026-11-27 15:39 to 15:52 UTC, in
      TDX here on the twin `c51beffc…` against the stand-in, `--continues --ready -0.6
      --button`, `/data/eth/shadow/press40`; nothing left this machine). The button had
      never run with rounds that go on from the block before. First run, 18 slots, a press
      of 0.01 ETH for three: in the pressed slots no round went on (0 of 79), each round
      carried another payment (23, 29 and 28 of them), a round took 0.24 to 0.41 s where
      the slots around took 0.2, and one slot's last round came out with nothing in it, so
      that slot's last bid would have been unpaid. Why: the payment was signed anew for
      every round, a signature is drawn at random, so each round's payment was another
      transaction, and the guest, not finding its last block's payment proposed, started
      over. Now a block's payment is signed once and proposed again as it is
      (`payment_of`, `with_payment`; five cases in `scripts/press-check`). Second run, 40
      slots, the same press: one payment a slot, every round of the three pressed slots
      went on (176 of 176), 51 to 73 rounds a slot at 0.14 to 0.18 s, the last blocks worth
      0.0143 to 0.0153 ETH where the slots around were worth 0.005 to 0.010; in the first
      pressed slot the 16 rounds before the press carried none. In all 2,004 blocks built,
      1,698 sent, every one valid; no round empty; no slot outside the press carried a
      payment; afterwards the button said nothing armed and nothing spoken for. The
      stand-in's copies were removed.
      **The feed on Google Cloud runs with `--button` since 2026-11-27 15:52 UTC** (the test
      wallet's key, which held 0.227 ETH then): its first nine slots had a bid each, 182
      blocks sent, all valid, no payment in any, and the button said nothing armed.
      **Pressed once, by the owner, and a block taken from Google Cloud** (2026-11-28
      13:20:36 UTC: `builder/press /data/eth/shadow/gce-live KEY.pem 0.01 5`, slots 15754002
      to 15754006). The first of the five was taken: block 26513991, slot 15754002, 13:20:47
      UTC, hash `0x584d6d7822c32cdd7fa383f254038426fcc3c643565ec28edee3d3a8269ed0b2`, extra
      data `cluck`, 107 transactions, 45,673,701 gas, fee recipient `0x156ffF06…7c7ED0`.
      - Checked: the node here has the block under that hash, and the hash is the one in the
        feed's record of the slot (`landed`); Flashbots' relay and Titan's list it as
        delivered, slot, hash, 107 transactions and value 0.011759120049559639 ETH, under
        the running guest's key `0x96b099d9…928e3604`; Ultrasound's, Aestus' and
        Agnostic's list nothing for the slot. The payment is the block's first transaction
        (`0x9ebbf0e8…a434537`), 0.01 ETH from the test wallet, status 1, 60,717 gas at 2.04
        gwei, 0.000124 ETH; the wallet went from 0.22714 to 0.21702 ETH. The same payment
        hash stands in all three rounds of the slot (signed once, as mended on 11-27).
      - The slot: three rounds, for the guest was starting over on large blocks (the second
        used 56 million gas): answers 8.64, 5.63 and 0.42 s before the slot began, worth
        0.01029, 0.01043 and 0.01176 ETH with the payment in each, all four relays answering
        200 to each. Flashbots' list has the last at 1.03 s before the slot and no bid of
        any other builder for it; Titan's has 2,897 bids of 36 builders, the highest not
        ours 0.00422 ETH. Without the payment ours was worth 0.00176.
      - After: the four slots that followed carried no payment (a press ends when a block
        of it is taken), the button says nothing armed and 0.01 of 0.05 ETH spoken for in
        24 hours, the feed bid on in every slot looked at (to 15754008), and the service
        did not stop.
      - Not shown by it: a block winning unpaid; a sealed transaction in a block from
        Google Cloud; a press that is not taken in any of its slots and runs out; when the
        proposer asked.
      Not built: a page with the button on
      it (it is a command), and anything that tells a sender their transaction went in.
      **A block taken with nothing paid for it** (2026-12-01 04:16:23 UTC): block 26532817,
      slot 15772880, hash `0x1b5a5ebd62a3459ed161bf3f7d0911c7232bb0777228815f2b8056adf69d1fe7`,
      extra data `cluck`, 156 transactions, 7,902,103 gas, fee recipient `0xC457E678…69959D`.
      The button was not pressed and no round of the slot carried a payment.
      - Checked: the node here has the block under that hash, and the hash is the one in the
        feed's record of the slot (`landed`, `payment_hashes` empty); Flashbots' relay lists
        it as delivered, slot, hash, 156 transactions and value 0.002713460967075731 ETH,
        under the running guest's key `0x96b099d9…928e3604`. The proposer was registered at
        Flashbots' alone of the four, so the slot's blocks went nowhere else. The wallet
        holds 0.21702 ETH as before, nothing armed, nothing spoken for.
      - The slot: twenty-six rounds, all valid, the last worth 0.00271 ETH; Flashbots' list
        has it received 0.647 s after the slot began, and the two before it 0.634 and 1.145 s
        before (0.00237 and 0.00211 ETH).
      - It was not the best bid on that list: 83 bids of fifteen keys for the slot, the
        highest 0.00310 ETH (received 1.03 s after the slot began), fourteen bids of ten
        other keys higher than ours, and seven keys whose latest bid when ours came in was
        higher (0.00274 to 0.00289 ETH, six of them received 0.02 to 0.15 s before ours,
        19 to 30 million gas each). The list does not say when a bid passed validation or
        when the proposer asked, so why ours was taken is not known; that a block of 7.9
        million gas is validated sooner is a guess.
      - By then this image had bid in 29,656 slots since 23:53 UTC on 2026-11-26, one of
        them paid for.
      - Not shown by it: that the builder competes; a sealed transaction in a block from
        Google Cloud; when the proposer asked.
      **A second block taken with nothing paid for it** (2026-12-06 05:48:59 UTC): block
      26569166, slot 15809343, hash
      `0xd8c77112b8816751335fecfa55415089a409ed146d7dffa95ed20d325e069679`, extra data `cluck`,
      157 transactions, 23,815,535 gas, fee recipient `0xa684e47A…ad0E54`. The button was not
      pressed and no round of the slot carried a payment.
      - Checked: the feeding side's node has the block under that hash, with that extra data,
        and the hash is the one in the feed's record of the slot (`payment_hashes` empty);
        Flashbots' relay lists it as delivered, slot, hash, 157 transactions and value
        0.001956964797434251 ETH, under the running guest's key `0x96b099d9…928e3604`. The
        other three relays list nothing for the slot: the proposer was registered at Flashbots'
        alone. The wallet holds 0.21702 ETH as before, nothing armed, nothing spoken for.
      - The slot: fifteen rounds, all valid, the last worth 0.00196 ETH; Flashbots' list has it
        received 0.706 s after the slot began.
      - It was not the best bid on that list: 113 bids of nineteen keys, the highest 0.00240
        ETH (received 1.90 s after the slot began, 59.99 million gas), sixteen other keys that
        bid more than ours at some time, and eight with a higher bid received before ours (up
        to 0.00212 ETH). Why ours was taken is not known.
      - By then this image had bid in 65,416 slots since 23:53 UTC on 2026-11-26, one of them
        paid for. The node, the beacon node and the feeder were in their virtual machine.
      - Not shown by it: that the builder competes; a sealed transaction in a block from
        Google Cloud; when the proposer asked.
      **The report as a page** (2026-12-01): <https://posix4e.github.io/cluck/report.html>
      (`docs/report.html`), about 2,000 words where `REPORT.md` has 15,000, linked from the
      other pages; `REPORT.md` stays as the full record. One figure on it stands nowhere
      else: from 23:53 UTC on 2026-11-26 to 04:47 on 12-01, 30,271 slots went by and a bid
      was sent in 29,807; 460 had no registration and four were built for with nothing sent;
      667,543 blocks sent, every one judged valid (`tools/day.py` over the 104 records).
      Not done: the page was not looked at in a browser before it was published.
    - **The door is open** (2026-11-25 18:41 UTC; `scripts/gce-door`, which says what it makes):
      <https://35-225-124-179.sslip.io>, on an e2-micro with Debian 12 beside the guest
      (`silo-door`, 10.0.2.20), Caddy from Debian in front with a certificate from Let's Encrypt,
      got 35 seconds after the machine started. Three firewall rules: 80 and 443 from anyone to
      that machine, nothing else to it, and from it to the guest's port (numbered before the
      guest's own deny rule). No SSH key, no service account; it is changed by running the
      script again. About ten dollars a month: the machine six, its address under four.
      The page is published: <https://posix4e.github.io/cluck/send.html>, linked from the two
      other pages, with the door's address in `docs/live/door.json`; CI holds the copies in
      `docs/` to those in `evm/demo/`.
      Run against it from here: `demo/test-send.mjs` with the door's address and the record
      of the running guest (the twelve checks held on a quote made for its own random bytes;
      a made-up message was kept; one sealed to another key did not open); a request to
      build posted to `/sealed` was refused by the door (400); the machine's ports 22, 8080
      and 5005 answer nobody from here. And the page in headless Chrome 154, served from this
      checkout, wide and at a phone's width: the twelve checks held on a quote made for the
      page's asking, which had not been seen in a browser, and made-up bytes pasted as a
      transaction were handed in and kept for a minute.
      **Seen while doing it:** for the slots a made-up message was kept (15734005, and five
      from 15734013), the feed's records have no verdict on the blocks sent, as the threat
      model says they would not: the guest shows the feeder no block while it holds a sealed
      transaction. Anybody can now bring that about for up to an hour at a time; what is
      left for those slots is the relays' answers. Counted apart from here on.
      Then the page as GitHub serves it, in the same Chrome: the same checks held.
      Not done: a real transaction through the door (it would be a spend); Firefox, Safari; anything that tells a sender their
      transaction went in; a name of the project's own in place of `sslip.io`'s; the
      door's machine is not kept up to date by anything but Debian's own unattended
      upgrades, which were not checked to be on.
      **The sender is shown the transaction's hash** (2026-11-25, late). When the builder
      has kept a transaction the page says its hash, worked out on the page from the bytes
      (Keccak-256, forty lines in `demo/send.js`: a browser has none of its own), so there is
      a name to look for on a block explorer. That is all: nothing here watches the chain for
      the sender, and nothing tells them it was dropped when its time ran out. Run:
      `node demo/test-send.mjs` (the hash of nothing, of `abc`, and of three transactions
      of block 26494797 as this box's node has them, one of each kind the page takes), and a
      new `node demo/test-send-page.mjs`, which runs the page's own script under Node with a
      document that is only what the script asks of one and a door that is only kept
      answers: sending stays shut until the key's quote has passed, what goes to the door
      is sealed and holds no eight bytes in a row of the transaction, a builder that did
      not keep it is said so, a door serving another key gets nothing. Both in CI. And the
      page with this change as GitHub serves it, in headless Chrome 154 (23:55 UTC): the twelve
      checks held on a quote made for its asking, the hash of the type 2 transaction above
      worked out in that browser's own engine came to the same, a transaction with blobs was
      refused on the page, and the browser reported no error; `live.html` there, all ten
      rows holding. Not run: a hand-in from the changed page in a browser, so the line with
      the hash has been seen only under Node (a hand-in to the live builder takes the
      feeder's check away for as long as it is kept).
  - **Against the blocks proposers took, from Compute Engine** (2026-11-25, the hour from 04:28
    UTC, the first on the image then there, of 04:27; `/data/eth/shadow/tools/gap.py` on the feed's record,
    asking six relays' public lists what each slot's taken block paid): 267 of 300 slots had a
    figure. Ours was worth 0.00176 ETH at the median and theirs 0.00525: 34% at the median, 80% at
    best, never more; summed 0.53 ETH against 1.70 (31%). The same hour: 1,612 blocks built,
    1,557 sent, all judged valid here; of 4,960 answers from relays 3,512 were 200, 1,445 were 202
    and 3 did not come in time; two bids were answered after their slot began, one by 0.79 s; six
    builds a slot, 1.08 s apart. Not done: what the taken blocks held that was public (the
    watcher that says so was not running).
  - **And again on the image of 17:09, with what was public** (the feed's three records from
    23:12 UTC on 2026-11-25 to 01:46 on the 26th, 769 slots; `evm/builder/tools/gap.py` on them,
    its output kept in `/data/eth/shadow/gce-live/gap-20261125-231236.txt`): 651 slots had a
    relay's figure. Ours 0.00187 ETH at the median against 0.00601: 31.5% at the median, 84.9% at
    best, never more; summed 1.47 ETH against 13.00 (11.3%), so the hour of 04:28 was a quiet
    one. Beside it `tools/seen.py` watched this box's pool for 600 blocks from 23:50 UTC
    (`/data/eth/shadow/gce-seen/`), and `tools/cover.py` joined the two, 600 slots in both: of
    the fees of what the taken blocks held that had been public a second before the slot, ours
    held 86% summed (1.24 of 1.44 ETH) and 90% at the median; three seconds before, 95% and 99%;
    at the slot's start, 80% and 84%. Our last block was ready 0.78 s before the slot at the
    median. So eleven parts in a hundred of the taken blocks' worth was ours, and of the rest
    nearly all was never in this node's pool: the public fees in those 600 blocks come to 1.56
    ETH in all. Which of the public fees ours lacked were lost to time (`cover.py` now
    says, by how long before the slot a transaction became public): of 0.311 ETH public by the
    slot's start and not in ours, 0.215 became public in the last two seconds, when our last
    round had already taken its transactions (it began 2.03 s before the slot at the median;
    nothing public in the last 1.5 s was in ours, and a quarter of what came 1.5 to 2 s
    before), and 0.096 was public earlier and left out: 27% of what came 2 to 3 s before, 7%
    of 3 to 6 s, 3% of 6 to 12 s.
    - **Why the earlier ones were left out** (2026-11-26; the same records, each such
      transaction looked up in the block that took it): 4,808 transactions were public half a
      second or more before the last round began and not in ours, 0.058 ETH of fees in the 600
      slots. 0.0195 ETH of it carried blobs, which this builder does not build with. 0.0181 was
      in slots whose last round came to nothing (the item below). 0.0109 was in rounds the
      feeder held to fewer than were pending, for time; 0.0041 where four hundred were pending
      and it was not among the best paying; 0.0036 where the guest took fewer than were
      proposed. 64 set code (type 4) and paid nothing to speak of; whether any of that kind
      gets in was not looked at. Two are left with no cause in the records, one of them a
      plain transfer paying 0.0017 ETH. The pool is not it: the feeder's way of watching it
      (the whole pool at each head, then a filter read once a round) held every one of 1,870
      transactions a filter read four times a second saw three seconds before their block, in
      25 blocks watched side by side.
  - **The first two hours on that image together** (04:28 to 06:28 UTC, 600 slots; the feed's
    records `20261125-042803.jsonl` and `20261125-052810.jsonl`, counted by a few lines of Python
    over their rounds; REPORT.md's figures are these): 3,172 blocks built, 3,102 sent, all judged
    valid here. Of the 70 not sent: 42 in the nine slots whose proposer no relay had a registration
    from, 26 the guest kept for paying no more than one sent, 2 too late. 9,934 answers from
    relays: 7,024 were 200, 2,907 were 202, 3 did not come in 1.5 s. Two bids' rounds ended after
    the slot began (by 0.6 s and 0.79 s; the rounds took 2.95 s and 2.51 s), each a round in which
    one relay gave no answer; whether the posts to the other relays in those rounds were late is
    not in the record. Last bid of a slot 0.81 s before it at the median; five rounds a slot, 1.1 s
    a round; of the last round of a slot 0.08 s gathering, 0.27 s proofs, 0.98 s asking the guest
    (request 2.2 MB). Flashbots' and Ultrasound's lists of bids received
    (`/relay/v1/data/bidtraces/builder_blocks_received?builder_pubkey=`) give the guest's bids with
    `"optimistic_submission":false` (looked at 2026-11-25, a few rows of each).
  - **Counted for REPORT.md** (2026-11-25): the modules of this project with a start-up routine in
    the image's map (`initialize_evm_…`, `initialize_silo_x2dos_…`) are 66 files of 14,660 lines,
    comments and blank lines included (48 under `evm/`, 10,540 lines; 18 of the OS, 4,120). (For
    the image of 17:09 UTC, with the work limit: the same 66 files, 14,776 lines, 10,656 under
    `evm/`.) The
    818 quote requests since the fix are 768 on a test machine and 50 on the running one.
  - **REPORT.md was read by a reviewer told to doubt it** (2026-11-25; a separate session that
    checked its figures against this file and the records). Mended from that: what a host can
    learn about a sealed transaction by putting its own around it was missing; the steps for
    checking did not say to check out the commit the record names; the hours given were not the
    running image's; the stack with no guard and the start-up routines that do nothing were not
    mentioned; the share of winning blocks was one figure of three. Not mended then: no size is
    given for a Linux builder's image, none having been measured here. (Since, one published size
    is given: 326,107,648 bytes for BuilderNet v1.6's TDX image for Azure, which is the
    `Content-Length` its download server gave for the image file linked from the release notes,
    asked on 2026-11-25 without fetching the file.)
  - **And read again, the same way, late on 2026-11-25** (a separate session, told to check the
    report against this file, the threat model and the scripts, and to run nothing). Mended from
    it:
    - The steps for checking the quote failed as written. The record names a commit older than
      the one it is written in, so at that commit `docs/live` is the record of the guest before;
      the report said to check out that commit and run the command "given there". It now says to
      build in a second checkout and check from the newest, with the commands, and
      `docs/live/builder.txt` (and `scripts/gce-live`, which writes it) says the same. Run as
      written at 23:50 UTC that day, with `git worktree` and commit 46a5cfe: the file came out
      `93068517…1e1372`, the one running, and `scripts/gce-check` said all five hold. The
      packages (mathlib, Jaune and the rest, with what was already compiled of them) were copied
      into the second checkout from the first instead of fetched, so the fetching was not run
      here; `image.yml` fetches them and does the same with two checkouts, and passes.
    - What the reproduction steps left out: Linux on x86-64, elan, the packages `gce-check`
      needs, how `scripts/gce-try` is called and that `SILO_GCE_FROM` needs a tag and is a range,
      where the feed looks for its nodes, the reth the patch is for, the quoting service's socket.
    - Stale: the threat model said the work limit was not in the running image; the report said a
      firewall rule lets in the feeder's address alone (the door's machine is let in too); it gave
      the feed's rule for stopping as it was before 15:07; "three slots in a thousand in the last
      run here" was of the run before the last; five lines of this file said "not yet" of things
      since deployed or published; `builder/shadow` still asked Jaune's builder by default in a
      mode nothing uses, which images now refuse.
    - Said more strongly than what was run: "anybody can build to the same file" (two machines,
      both ours or GitHub's); "every one judged valid" did not say what the validator does not
      judge (whether the parent is still the head, the randomness), though thirteen such blocks
      were refused for those; "only the 200s say a relay ran the block" rests on a few rows of two
      relays' lists; "most of what it lacks was never public" is one node's pool on one machine;
      the headline slots on Compute Engine did not say half were on the 4.9 MB images.
    - Wrong, recounted from the records: "since 12:47 … seven rounds a slot, and the last bid
      0.75 s" is 12:28, six rounds at the median and 0.76 s in the 600 slots from 12:48 (the
      image now running: seven, and 0.77 s, in 1,322 slots to about 21:30); the split of a round into
      0.35 s and 0.75 s was a subtraction from the median round, and the parts measured are of a
      slot's last round, 0.35 s and 0.98 s. Two times of day in this file were off by ten minutes
      and three (slots 15732467 and 15732348). The builder was dated to the 19th, when `evm/`
      began as a service that checks blocks; building and bids are of the 21st.
    - Not mended: the records the Google Cloud totals were counted from are still not published,
      so nobody else can recount them; what the taken blocks held that was public was not
      measured on Google Cloud. The programs that count the records are now in the repository
      (`evm/builder/tools/`: `health.py`, `live.py`, `intake.py`, `gap.py`, `seen.py`,
      `cover.py`; where this file says `/data/eth/shadow/tools/`, those are the ones), as they
      were used, each with what it does in its heading.
    - **And a count of the report's was wrong** (found the same evening, writing
      `evm/builder/tools/day.py`, which counts several of the feed's records as one stretch and
      gives the report's totals to 15:04 UTC exactly: 6,167 slots, 5,973 with a bid, 30,132 bids,
      97,241 answers). Of the 194 slots without a bid the report had 94 with no registration and
      seven built and not sent; the records say 89 and twelve. Five first slots after a start,
      whose one block paid nothing and was kept by the guest for that, had been put with the
      slots nobody was registered for.
    The reviewer did not check: anything outside this machine, the records themselves, anything
    that needs a build or a run, the Lean and C behind the security statements, the threat model
    outside the EVM section, most of this file.
  - Not done there: a look at how often the guest leaves the trust domain there.
  - [x] **The feed stopped itself at 06:40 UTC on 2026-11-26, and was started again at 15:03 with
    a new rule**: 65 of the 966
    answers from relays over fifty slots were refusals, 64 of them "block accesses blacklisted
    address: 0x6Fac4D18c912343BF86fa7049364Dd4E424Ab9C0", from Flashbots' relay and Titan's, for
    blocks of slots 15737590 and 15737594 to 15737598 (25 in one slot: every round's block, to
    both). Ultrasound's and Aestus's took the same blocks, and the node here judged them valid.
    Such refusals had come before (37 in the hour from 23:12 UTC, 25 in the next) and stayed
    under one in twenty. The last blocks of three of those slots have no transaction in common,
    so it was several transactions touching that address, not one left pending. Whether to leave
    such transactions out, or to keep such blocks from the relays that refuse them, was the user's
    to say: they said the second (2026-11-26), so nothing is left out and the relays that take
    such blocks still get them.
    - The rule, in `builder/shadow` (`turned_down`): a relay that refuses a block for that reason
      is sent no more on that head, so a slot costs it one refused block and not one a round. With
      that the five slots would have been about a dozen refusals, under the feed's limit.
    - Started again at 15:03:24 UTC on 2026-11-26 on the same image and the same guest (the note of
      why it stopped is kept beside the records as `STOPPED.20261126-0640`). Its first eleven
      slots: a block in each, all judged valid, 56 answers of 200 and 38 of 202, none refused.
      Not yet seen: a blacklist refusal under the new rule.
    - What the image had done on Compute Engine by then, 17:12:59 UTC on 11-25 to 06:40:11 on
      11-26 (`day.py` on the fourteen records from `20261125-171250.jsonl`): 4,037 slots, a bid
      sent in 3,964 (98.2%); 65 with no registration at any relay, 7 built and nothing sent, 1
      asked and nothing built (the last, as the feed stopped). 25,670 blocks built, 24,938 sent:
      24,905 judged valid by the node here and 33 with no verdict, all in the hour from 18:12 on
      the 25th, when the door was tried with made-up messages (the guest shows no block while it
      holds one). None found badly signed. Five rounds ended after their slot began (0.26 to
      0.85 s). Seven rounds a slot and the last bid 0.78 s before the slot at the median, 0.64
      for one slot in ten; 182 slots whose last round had nothing in it. 79,396 answers: 55,287
      of 200, 23,958 of 202, 128 of 400 (126 for a blacklisted address, four addresses:
      0x6Fac4D18…, 0x1b8579cF…, 0xeb507eFa…, 0x252A8Bd2…; one "payload attributes not (yet)
      known"; one "could not find parent block"), one 500, two 503, 20 with no answer in the
      time allowed. No block taken by a proposer. The day of numbers meant for this image ends
      here, at thirteen and a half hours. `REPORT.md` has these.
  - [ ] **One slot in twenty, the last round comes to nothing: its request is too long in coming**
    (found 2026-11-26, looking for why public transactions seen in time were not in our blocks).
    From Compute Engine since 17:13 UTC on 2026-11-25, 3,096 slots: in 143 the slot's last round
    built a block with no transaction in it, which the guest keeps back as paying no more than
    one already sent, so the slot's last bid was an earlier round's, 3.1 s before the slot at the
    median where it is otherwise 0.78 (`builder/tools/day.py` counts them). The time a request
    allows for transactions is counted from its first bytes at the guest
    (`Evm.Machine.buildWith`), and in these rounds the request used it up arriving: by the
    guest's console (`builder/tools/coming.py` on the last 4,146 rounds, 42 of them such) a
    request of 2.2 MB was 380 ms in coming at the median and 812 for one in ten, where the round
    before each, 1.7 MB, was 122 ms. The guest then took 0.39 s over the block with nothing in
    it, which is also more than the 0.2 s the feeder counts a round to cost empty.
    - The last round of a slot is the one the feeder waits before, to begin it as late as it
      can, and the connection is quiet meanwhile. This machine's Linux lets a quiet connection's
      sending window fall back (`net.ipv4.tcp_slow_start_after_idle` is 1, and the congestion
      control is cubic with its early exit from slow start). Every round follows some quiet, so
      every request comes slower than it could (80 ms a megabyte at the median, over a path of
      12 ms).
    - **The window does fall back, by the feeder's own readings** (the run of 05:11 UTC on
      2026-11-26, 300 slots, 1,713 rounds; "link" in each round's entry is what Linux says of
      the connection, TCP_INFO, before the request and once it is handed over). Before a
      request the connection had been quiet 0.97 s at the median and its window stood at 127
      packets (a tenth under 68). In the 1,518 rounds whose request the kernel took at once,
      the window read straight after was 10 packets in 984 and 30 or fewer in 1,484. So a
      request of one to three megabytes sets out with a tenth of the window the one before it
      ended on. Of that hour's 12 last rounds with nothing in them, 8 were such; the other 4
      were requests of 1.7 to 8 MB that took 0.24 to 1.1 s only to hand over.
    - **But what makes a request slow is how far the window can grow, and lost packets set
      that.** Of that hour's requests of 1 to 2.6 MB handed over at once from a window of 10,
      the 592 that ended on a window of 80 packets or more took what such a round takes; the
      133 that ended on 40 to 80 took 0.10 s longer at the median, and the 17 that ended under
      40 took 0.37 s longer. Six minutes of `ss -ti` on the connection (06:20 UTC): the size
      above which the window grows slowly fell three times, each time as packets were sent
      twice (96 of 225,265 in those minutes), and stood between 135 and 300. Where they are
      lost, on the way or at the guest's card, is not known. So the window is held near 150
      packets, now and then far lower, and a request of 1.7 MB is 1,200: ten round trips at
      the best. From the run of 07:10 UTC each round's entry also has where the window stood
      when the answer came, the size above which it grows slowly, and the count of packets
      sent twice.
    - `sudo sysctl -w net.ipv4.tcp_slow_start_after_idle=0` on this machine (root; asked of
      the user on 2026-11-26) would spare each request the climb from 10 packets, three round
      trips or so. It would not lift what lost packets set, so it is not the remedy it was
      taken for, and the ask is withdrawn. What would be: requests a tenth the size, by the
      guest keeping the nodes, codes and headers it has been sent. Of two requests saved for
      blocks one after the other (26497543, 26497544), the second's nodes were 22 in a
      hundred new by bytes, its codes 29, its headers one of 255.
    - **The guest keeps what it was sent; on Compute Engine since 15:18 UTC that day** (2026-11-26;
      `Build.Kept` in `Evm/Build.lean`, a request that begins `JBLF2`; `--keeps` to
      `builder/shadow`, which gives the guest only what no request since it last forgot gave
      it; THREAT_MODEL.md says what that exposes). Nodes and codes are kept by hash and the
      last 255 headers by theirs, up to 16 MiB given, then all forgotten; the feeder has the
      guest forget on a head's first round when it is three quarters of the way there.
      `build-test` has the guest's side (the same answer with everything given, with nothing
      given, with the newest header alone; no block from what was forgotten), on the fixtures
      and three blocks of mainnet; `scripts/round-check` the feeder's account of what the
      guest holds. Tried here on 25 slots (blocks 26498036 on, a guest in a trust domain, the
      stand-in for a relay): 235 blocks, every one built and judged valid; a request was
      155 KB at the median (a head's first 344 KB, a slot's last 252 KB) where whole it would
      have been 2.4 MB; ten rounds a slot. Then a thousand slots here with it
      (`/data/eth/shadow/gate1000q`, 08:07 to 11:27 UTC, blocks 26498073 on, the image
      `950803d4…` and its twin in a trust domain, the stand-in for a relay): a bid in every one
      of the thousand; 11,325 rounds, 11,320 blocks built and judged valid, five a head's
      first round answered with a witness that fell short (status 6; seven the run before,
      without keeping); eleven rounds a slot where it was ten; a request 121 KB at the median,
      one in ten over 358 KB, the largest 11.4 MB; a round 0.65 s, of it 0.31 s asking the
      guest; no round ended after its slot began; the last bid 0.87 s before the slot at the
      median. The last round came to nothing in 25 slots and to fewer than a round before in
      38, as many as without keeping (65): the margin the feeder learns settles there by its
      rule, whatever a round costs. Not run: the heap with the most kept and the longest
      request at once. (The second trial, five slots after the feeder's account was put
      into functions of its own, was 56 blocks, all valid; the commit that says 59 miscounts.)
      - **On Compute Engine it takes a sixth off a round and does not end the wasted last
        rounds** (2026-11-26, 09:15 to 11:14 UTC; a second trust domain, `silo-keeps-test` in
        `silo-test2`, with the image `950803d4…`, since deleted; fed from here with `--guest`
        and neither `--live` nor `--guest-sends`, so the guest returned each block and sent
        none anywhere, and the feeder judged each before the next round, which makes a round
        a little longer than a live one; `/data/eth/shadow/gce-keeps`). 300 slots with
        `--keeps`, then 300 without on the same machine:

        |  | keeping | everything each round |
        |---|---|---|
        | blocks built and judged valid | 1,937 of 1,939 | 1,640 of 1,642 |
        | rounds a slot, median | 7 | 6 |
        | a request, median (a slot's last) | 206 KB (248 KB) | 1.53 MB (2.21 MB) |
        | a round, median (one in ten over) | 0.89 s (1.19) | 1.07 s (1.53) |
        | of it asking the guest | 0.50 s (0.69) | 0.65 s (1.00) |
        | slots whose last round had nothing in it | 6 | 10 |
        | last block with something in it, before the slot: median (one in ten over) | 0.81 s (0.98) | 0.84 s (1.38) |
        | rounds ended after their slot began | 0 | 1 |

        The two blocks not built in each were a head's first round answered with a witness
        that fell short (status 6), as in every run here with or without keeping (seven in the
        thousand slots before). With keeping 18% of the bytes were sent; the guest was told to
        forget 35 times: 33 on a head's first round, once in nine slots, and twice on the
        round after one that fell short.
      - **Why six last rounds still came to nothing**: each allowed the guest 193 to 382 ms
        for transactions, where a slot's last round allows 480 at the median, and the guest
        had used that before the first went in. What it does before the first is mostly
        finding who signed each transaction proposed (`Build.openTemplate`): by
        `build-why` here on one whole request of that run (180 transactions, 3.4 MB), 296 ms
        in all, of them 40 for a block with no transaction proposed, 128 for the signers
        (0.71 ms each; the same request with a gas limit nothing fits under) and 128 for
        running them. Compute Engine's processors take about 1.7 times as long. And the
        learned margin above settles, by its own rule, where one waited-for round in sixteen
        fails. Next: the signers kept from one request to the next, below.
      - **The signers are kept too: some 40 ms off a request here, half of what was first
        measured** (2026-11-26; `Build.Signers`: who signed each transaction of the last request
        read with what was sent before, under the hash signed, taken only for the same
        signature on the same chain; the machine's own added transactions left out of it;
        THREAT_MODEL.md has what it adds). `build-test`: 934 checks with three blocks of
        mainnet (the same block with the signers handed in; one kept under another signature,
        chain or `r` not taken; one under the transaction's own taken). `build-why` on the
        request above: 290 ms, and 170 handed its 175 signers. Images `evm-os`
        `a07875d4…` and twin `83575c82…`: `check-secret-code tdx`, `stack-check tdx` and
        `run-fixtures tdx --limits --key` as they should be. Measured like for like: the 74
        requests of six slots here (kept as they were sent, the time allowed set to none, so
        every transaction proposed is tried) put in the same order to the image before
        (`950803d4…`) and to this one, each in a trust domain: every answer the same block
        from both. Put once to each, minutes apart with other work on the machine, the guest
        took 324 ms a request at the median before and 252 now, and that was written here and
        told as the measure; it did not hold. Put three times to each, turn about, with only
        the feed running beside (15:15 UTC): 256, 251 and 260 ms at the median before and
        210, 236 and 202 now; request by request, by the median of the three, 251 before and
        208 now, 36 ms less at the median and 39 on average
        (`/data/eth/shadow/signers-try/again`). A trial of 25 slots through the feeder (266
        blocks, all valid) showed nothing either way, in another hour with other
        transactions.
      - **1,000 slots on the twin of that image** (`/data/eth/shadow/gate1000r`, 11:50 to
        15:10 UTC, blocks 26499186 on; the feeder of the same commit with `--keeps`): a bid
        in every slot; 11,473 rounds, 11,466 blocks, all valid. Seven rounds were answered
        that the witness fell short: six a head's first, and one a slot's thirteenth and last
        (the same answer, after 162 ms of building; the slot had its twelve bids). Twelve
        rounds a slot at the median, eleven in the run before. A round 0.64 s at the median
        (one in ten over 0.91), 0.31 s of it asking the guest (0.46). By the guest's own
        count a request took 287 ms (430) where the run before had 290 (455), with more in
        the blocks: at blocks of like size, asking it took 0.30 s where 0.32 for 50 to 100
        transactions, 0.37 where 0.40 for 100 to 150 and 0.46 where 0.50 for 150 to 250, and
        within a slot a transaction more in the block cost 1.48 ms where it had cost 1.94.
        The last bid 0.85 s before the slot at the median. One round ended after its slot
        began, the run's first, begun in the middle of a slot. The last round came to nothing
        in 19 slots and had fewer transactions than a round before it in 46 (25 and 38 in the
        run before).
      - **What a slot's last round is allowed decides how it comes out** (the two runs of
        1,000 slots above, last rounds that were waited for, by the time left the guest for
        transactions): under 100 ms, 20 came to nothing and 2 had fewer than a round before,
        none held; 100 to 200 ms, 21 nothing, 56 fewer, 162 held; over 200 ms, 2 nothing, 25
        fewer, 1,674 held. On Compute Engine (the two runs of 300) the line is at about 300
        ms: under it 7 nothing, 9 fewer, 26 held; over it 4, 12 and 490. A round builds its
        block from nothing, so one given less time than the round before used cannot do as
        well; the next change is for a round to go on from the block before (not done).
      - **On Compute Engine with the signers kept, a tenth off the guest's time for a block of
        like size** (2026-11-26, 11:53 to 12:53 UTC; image `a07875d4…` in a test trust domain,
        300 slots with keeping, no relay, each block returned and judged here; the machine
        deleted after). A block in every slot; 1,965 of 1,967 valid, the two a head's first
        round fallen short as before; none ended late. Beside the 300 slots of the image
        before, from 09:15 to 10:14 UTC and in a quieter hour (61 transactions in a block at
        the median then, 75 now), medians, one in ten over in brackets:

        | | signers kept | image before |
        |---|---|---|
        | a round | 0.85 s (1.14) | 0.89 s (1.19) |
        | of it asking the guest | 0.48 s (0.65) | 0.50 s (0.69) |
        | the same, blocks of under 50 transactions | 0.39 s | 0.40 s |
        | of 50 to 100 | 0.47 s | 0.52 s |
        | of 100 to 150 | 0.55 s | 0.65 s |
        | of 150 to 250 | 0.67 s | 0.75 s |
        | slots whose last round came to nothing | 7 | 6 |
        | last block with something in it, before the slot | 0.83 s (1.06) | 0.81 s (0.98) |

        So it is worth 50 to 100 ms on a full round there and nothing on an empty one, and
        the last rounds that come to nothing are as many: those are the learned margin's own
        rate (above), not the guest's speed. The two runs are different hours; only the rows
        by block size compare like with like, and roughly.
      - **Where a request's time goes, part by part** (2026-11-26; `build-why --each DIR`, new:
        the 74 requests above built one after another with keeping, not in a trust domain,
        where everything takes about two thirds of what it does in one; milliseconds on
        average, and for the smallest and largest of them, 11 and 179 transactions): reading
        the request with what is kept 1; before the first transaction 33 (29 to 61), of which
        decoding the 255 headers and checking that they are a chain is 12 every time;
        the transactions 27 (5 to 76); ending the block 31 (5 to 66), of which the state root
        19 (4 to 42), the receipts' root and bloom 9 (0 to 22), the transactions' root 1,
        closing 0. Signing the bid is 25 to 36 more (`bls-test`, two runs: 20 and 28 making
        the message a point of G2, which is Jaune's arithmetic, and 5 and 8 the key times it,
        which is this project's). So of some 120 ms the transactions are 27: a round that went on from the
        block before would save a quarter, and the larger part is work that is the same every
        round (the headers, the signing) or done over the whole block every round (the
        roots). Next, in this order: the headers checked once and kept as checked; the
        message made a point of G2 by this project's own arithmetic; then going on from the
        block before, and the roots with it.
      - **The headers are checked once, when given, and kept as checked** (2026-11-26, not in
        an image yet; `Build.Link`, `Request.ancestry`). `Kept.take` decodes and hashes the
        headers a request brings, one for a new head and none for the rounds after, and
        `begin` and the block's environment take the kept ones as they are, where each of
        them decoded and hashed all 255 again. `build-test`: 940 checks with three blocks of
        mainnet (the three requests of the keeping checks are each handed all their headers
        as checked, and one read from bytes never is; headers given out of order, or one that
        is no header, join nothing, build nothing and leave what is kept as it was).
        `build-why --each` on the 74 requests: before the first transaction 14 ms on average
        where 33, the rest as it was, so 72 ms a request where 92, signing apart. Not run:
        an image, a trust domain, slots.
      - **A bid's message is made a point by this project's arithmetic** (2026-11-26, not in
        an image yet; `Evm/Sign/Hash.lean`). The map to the curve, the isogeny and the
        cofactor are done on `Evm/Sign/Field.lean`'s elements with projective points, where
        `JauneConsensus` did them on `Nat` with a division for every addition of points.
        `bls-test`: 55,245 checks passed, among them the points of 90 messages the same as
        `JauneConsensus.hashToG2`'s and the signatures of 23 keys byte for byte its own;
        hashing a message 5.2 ms where Jaune's took 28 in the same run, the key's part 8 as
        before (with the feed running beside; 20 and 5 on a quiet machine before). Still
        Jaune's in a signature: SHA-256 for the first step, the constants, writing the point
        as bytes. Not done: the field's own squaring and a three-product multiplication in
        the extension, which would take a third off again. Not run: an image,
        `check-secret-code`, slots.
      - **Those two together, in a trust domain: a request takes less than half** (2026-11-26;
        images `evm-os` `b1f0683b…` (4,057,600 bytes) and the stand-in's twin `e9bf5a55…`,
        commit 224624c; `check-secret-code tdx`, `stack-check tdx` and `run-fixtures tdx
        --limits --key` as they should be, the bid's signature found good from outside). The
        74 requests put three times each, turn about, to the image running on Compute Engine
        (`a07875d4…`) and to this one: by the guest's own count 258, 252 and 217 ms a request
        at the median before and 106, 116 and 115 now; request by request, by the median of
        three, 240 before and 108 now, 142 ms less at the median (57 to 171), and every answer
        the same block (`/data/eth/shadow/signers-try/again2`). That is far more than the 44
        ms the same two changes save outside a trust domain: what they took out is Jaune's
        work on `Nat` and on lists, which the guest's own small runtime does much more slowly
        than Lean's does on a workstation. So what is still Jaune's in a request is where to
        look next: decoding the transactions, the receipts' root, the header's checks.
        **1,000 slots on the twin** began at 15:48 UTC (`/data/eth/shadow/gate1000s`), with
        nothing else built or run on the machine but the feed until it ends.
      - **The feeder's rule for when to begin a round assumed a slow guest** (2026-11-26;
        `need_of` in `builder/shadow`). It took a round to need the guest's time and a sixth,
        while the guest is told to stop adding transactions a quarter second before the block
        is due: the round that is waited for was allowed 0.2 s less than the round before
        had used, less a sixth of it. With the guest at 0.5 s a round that was a small
        shortfall which the learned margin covered; at 0.15 s it allowed the round nothing,
        in three of the first eight slots of the run on the faster image, until the margin
        had learned 0.16 s. Now a round needs what the one before took and the time kept for
        finishing, which is that margin where it had settled, and the learned margin may go
        a tenth of a second the other way. `round-check` as it should be, with its cases
        changed to say this. The feed takes it up at its next hourly start; the 1,000 slots
        under way run on the rule before.
      - **On Compute Engine since 2026-11-26 23:53 UTC** (`evm-os` `03394a79…851ad7`,
        4,160,512 bytes, commit d80ba28: the engine's fix, blocks and state roots that go on,
        the receipts' root by this project's trie, the faster signing; in place of
        `b1f0683b…`). **Its 1,000 slots here first** (`/data/eth/shadow/gate1000t`, on the twin
        `c51beffc…`, 20:19 to 23:39 UTC, `--continues --finishing 0.15`): a block sent in 998
        slots; 34,298 rounds, 34,294 blocks built and every one judged valid, four first rounds
        of a head fallen short of witness; 32,984 rounds went on, and all 121 that were built
        from nothing after a round that could have been gone on from were of blocks past half
        the gas cap; 36 rounds a slot at the median, a round 0.18 s, the guest 0.05 s of it;
        the last block 0.83 s before the slot. The console: no line of a stack run out or of
        memory. **The two slots with nothing sent** (15742348, 15742463) had one round each,
        10.5 MB after 7 s of gathering 1,150 and 923 proofs: one block empty with 377 ms
        allowed, the other of 50 transactions and 49.5M gas ended 1.55 s into the 0.91 s
        allowed and kept back by the guest ("ended too long after the time allowed"; twice
        more in slots that had other bids). **Two more slots' last round was empty**
        (15742184, 15742560): their block was past half the gas cap, so it was built from
        nothing, with 1 ms and 70 ms allowed; the bids before stood. **One round ended 1.15 s
        after its slot began** (15742424: 8.7 MB, 3.2 s of gathering; the bid before it 2.9 s
        before the slot). The feed was stopped at 23:48:49 and started at 23:53:28 with
        `builder/feed … --continues` (the unit's line changed with it); `run-fixtures tdx
        --at`: every answer the expected one and a bid signed by its key (`0x96b099d9…`);
        `scripts/gce-live` wrote `docs/live/` (challenge the hash of block 26502784) and said
        all five hold. First twenty slots: a bid in each, 22 rounds a slot, a round 0.32 s and
        the guest's part with its posts 0.19 s (0.52 and 0.35 on the image before), 357 blocks
        sent and all judged valid, 395 of 423 rounds gone on, one 429 and then that relay
        paced. **Open: a block past half the gas cap is built from nothing every round, and
        with little time left that round is empty; a day of numbers; what the kept block takes
        of the heap (the 1,000 slots did not run it out, and no more is known); whether a
        relay other than Ultrasound's minds 20 to 40 posts a slot, none has said.**
      - **What `b1f0683b…` did there, 19:15 to 23:48 UTC** (`builder/tools/day.py` on its five
        records): 1,368 slots, a bid sent in 1,311 (95.8%); 24 with no registration at any
        relay and **33 built and nothing sent**, where `a07875d4…` had none in 1,155: the
        slot's only or last block had nothing in it. 16,177 blocks built and 15,474 sent, all
        judged valid; none after its slot began; twelve rounds a slot, 0.52 s a round, the last
        bid 0.85 s before the slot at the median; 38 slots whose last round was empty; 44,562
        answers, 38,514 of 200, 6,034 of 202, five of 429, five of 400 (two "unknown parent
        hash", one "submission for wrong slot", one "bid_slot … delivering", one "simulation
        failed: could not find parent block"), four of none.
      - **Bids go on into the slot** (since 02:14:34 UTC on 2026-11-27; `builder/feed --into 0.6`,
        which is `builder/shadow --ready -0.6`). What it rests on: the relays' public lists say
        when a bid was received, and for 150 slots in a row (15743100 on, 01:00 to 01:30 UTC,
        `builder/tools/taken.py`) 130 had a block taken through a relay and 88 of those a time
        for the bid that was taken. None of the 88 had reached its relay before the slot began:
        three had by 0.85 s after (0.11, 0.63, 0.73 s), 45 between 0.85 and 1.1 s, 21 between
        1.1 and 2 s, 19 later, the median 1.07 s. Ours ended 0.85 s before the slot. And over
        the last two seconds before its last bid our block gained 8% of its worth a second
        (568 slots of the two hours before; the median slot 7.5%). So until now the comparison
        with the taken block was of a block made nearly two seconds sooner.
        - Tried here first: 40 slots against the stand-in (`/data/eth/shadow/late40`, the twin
          `c51beffc…`): a bid in all 40, 1,331 blocks, all valid, 43 of them ended after the
          slot began; the slot's last block worth 4.1% more at the median (10.1% at the mean,
          30 slots) than the last one that was ready 0.7 s before the slot.
        - Live, the first 27 slots (`builder/tools/reached.py`): the last bid of ours that
          Flashbots' relay lists reached it 0.40 s after the slot began at the median, 0.21 s
          before its answer was here; the bids taken in those slots reached their relays at
          0.97 s. 1,264 answers in the first 23 slots, all 200 or 202 but one 429; all blocks
          valid.
        - The first hour whole (02:14:35 to 03:14:23, `day.py`, `gap.py`): 300 slots, a bid in
          294 (five with no registration, and the slot the feed began in); 6,569 blocks built,
          6,082 sent, all valid; 284 rounds ended after their slot began, in 283 slots; the
          last bid's answer 0.55 s after the slot began at the median; 22 rounds a slot; 16,932
          answers, 15,356 of 200, 1,574 of 202, one of 429, one post unanswered; no refusal.
          Within the slots, the last block against the last one whose answer was here 0.7 s or
          more before the slot (283 slots, 1.51 s apart at the median): 11.2% more summed, 8.8%
          at the median, a quarter under 3.9% and a quarter over 17.3%. Against the taken
          blocks (250 slots): 31.5% at the median, 10.3% summed, 80.2% at best; the taken
          blocks paid 7.0 ETH in all, where those of 23:53 to 00:53 paid 1.5, and ours 0.72
          against 0.45.
        - A relay refuses what comes after it has handed the slot's block over. The feeder
          takes a refusal that comes after the slot began to mean that (`slot_over`), sends no
          more for the slot, and the feed does not count it against the blocks. None came in
          the first two hours (the first, at 04:29, is below). A refusal for another reason that
          came that late was taken for one of these once, in slot 15743779 (03:15 UTC):
          Ultrasound's "builder not in proposer's trusted list", which it had said to the 21
          blocks before it in that slot. Since the feeder's start of 04:14 a relay that refused
          a block on the head before the slot began is not read that way, and a relay that
          says "trusted list" is sent no more on that head, as one that says "blacklisted
          address" is not.
          The same happened once more, in slot 15743969 (04:17): a relay's first "blacklisted
          address" on that head came 0.24 s after the slot began. Since the start of 05:14
          neither of those two refusals is ever read as the slot being over.
        - **The first refusal for coming late**, slot 15744140 (04:29 UTC): the last round's
          answers were back 0.68 s after the slot began (the round took 0.56 s, the link
          having stood still most of a second); Ultrasound answered 400 "submitted block is
          for past slot" and the other three 200. The feeder took it as meant.
        - What relays said to everything that came after a slot began, 02:14 to 05:19 UTC
          (931 slots, 889 rounds whose answers were back after the slot began, 2,828 answers):
          under 0.5 s after, 260 rounds, 792 answers of 200 or 202 and one 400 (the
          blacklisted address above); 0.5 to 0.7 s, 503 rounds, 1,617 and two 400 (the trusted
          list above and the one for coming late); 0.7 to 1 s, 114 rounds, 375 and none; later,
          to 1.92 s, 12 rounds, 39 and two posts unanswered. So in three hours no relay
          refused by the clock: the one refusal says the slot was past, which is the relay
          knowing the slot's block already.
        - The second, slot 15745729 (09:46 UTC): a last round that took 1.3 s had its answers
          back 1.35 s after the slot began; Titan answered 400 "late sim, already on next
          slot", Ultrasound 202 and the other two 200. Taken as meant. So two relays' words
          for it are known, and both are about the slot, not the clock.
        - **A last round with nothing in it, once** (slot 15745769, 09:54 UTC; the only one on
          this image outside the slots a feed's hour began in). The ninth round took in 35
          million gas more than the one before it, which put the block past half the gas
          cap, so every round after it started over in the guest (0.7 s there and not 0.25).
          The feeder timed the last round by the one before, and its request, having waited,
          took 0.25 s longer to gather: the guest was left 0.52 s for transactions and put
          none in. The slot's bid was the one from 1.75 s before the slot. How often the
          cause is there: of 3,127 slots since 23:53 on the 26th, 62 had a block over half the
          cap (2%), and those slots have four rounds at the median where the others have 25; in 61
          the last round still gave a block. What would mend it is in the guest (going on
          when the clock is too short to start over) or a margin in the feeder for a last
          round after one that started over; neither is begun, for one slot in 3,000.
        - How the bids lie about the slot's start (923 slots of those): the rounds follow each
          other 0.33 s apart, then the feeder waits for the last one, which is begun so as to
          end at the 0.6 s; between the answer to the bid before it and its own lies 0.99 s at
          the median (a tenth under 0.67, a tenth over 1.43), half of it waiting and half the
          round, which takes 0.51 s where the others take 0.33 s. So from about 0.45 s before
          the slot to 0.55 s after it one bid is made, at the end.
        - **The day of numbers at 0.6 s**, 02:14:35 UTC on the 27th to 02:51:11 on the 28th
          (25 records; `day.py`, and `gapday.py`, which asks each relay for its list by the
          page and so can take a day at once): 7,384 slots, a bid in 7,277 (98.6%), 106 with
          no registration, one built and nothing sent (the slot the feed first began in),
          none with no record. 174,950 blocks built, 166,271 gone on, 160,542 sent, all
          judged valid. 24 rounds a slot, a round 0.35 s (a tenth over 0.58 s, 0.21 s of it
          the guest's), the last bid's answer 0.54 s after the slot began. 438,503 answers:
          401,107 of 200, 37,267 of 202, 47 posts unanswered, 82 refusals (25 of 429; 23
          "trusted list"; five "blacklisted address"; 13 for a past slot; four "payload
          attributes not (yet) known"; two "could not find parent block"; ten of 500, 502,
          503 or 520). No block taken by a proposer; no press; the feed never stopped itself.
          - By how late the answers were back (after the slot began): under 0.5 s, 1,873
            rounds, 5,629 answers of 200 or 202 and one for a past slot ("submission for past
            slot", a third wording, at 0.42 s); 0.5 to 0.7 s, 4,178 rounds, 13,368 and four
            (0.53 s from two relays in slot 15749308, 0.62 and 0.68 s); 0.7 to 1 s, 912
            rounds, 3,019 and none; later, 81 rounds, 246 and eight, all Titan's "late sim,
            already on next slot" at 1.30 to 1.63 s. So the refusals under a second are a
            relay knowing the slot's block already, and Titan's begin at 1.3 s.
          - Against the taken blocks (6,290 slots a relay lists): 44.6% at the median, 12.8%
            summed (0.00282 against 0.00653 ETH at the median, 21.2 against 166.0 summed).
            Worth more once: slot 15748374, ours 0.00555 with its answer back at 0.55 s, the
            taken one 0.00549 through agnostic-relay.net, which is not posted to. With
            0.005 ETH added ours would have been above in 4,134 (66%), with 0.01 in 5,163
            (82%); the hour of 02:14 alone had given 48% and 70%.
          - Inside the slots (7,234): the last bid 12.1% more summed than the last one whose
            answer was back 0.7 s before the slot, 9.9% at the median, 1.47 s apart.
          - `reached.py`, 30 slots in each of the hours from 05:14, 13:13 and 22:52 (86 with
            a bid): our last listed at Flashbots' or Ultrasound's relay 0.40 s after the
            slot began at the median, 66 of the 86 after it; the 45 taken bids with a time
            1.02 s after, a tenth by 0.86 s, four by 0.85 s, none before the slot.
          - Last rounds with nothing in them, outside the slots a feed's hour began in: three
            (15745769 above, 15747155, 15750747). Slots with a block past half the gas cap:
            89 of 7,384 (1.2%), six rounds at the median. Not mended. In 11 of the 24 hourly
            restarts the new run's first round for the slot it began in was empty; the run
            before it had bid in that slot.
        - **Later: 0.9 s, since 02:58:31 UTC on 2026-11-28** (`--into 0.9` in the service's
          command; the owner's go of 11-27, to follow the day of numbers). What it rests on:
          none of 912 rounds back 0.7 to 1 s after the slot was refused for coming late, and
          the taken bids reach their relays at 1.02 s. What it risks: more last rounds past
          Titan's 1.3 s. Not looked at: whether a bid that reaches a relay that late is judged
          by it in time to be offered.
        - **Judged over its first ten hours and kept** (02:58 to 12:57 UTC on 11-28, ten runs,
          against the ten runs from 03:14 to 13:13 the day before at 0.6 s;
          `builder/tools/day.py`, `gapday.py`). A bid in 2,949 of 2,996 slots, 98.4%, as the
          day before (2,950 of 2,997); 66,422 blocks sent, all judged valid; the answer to a
          slot's last bid 0.84 s after the slot began at the median, a tenth past 1.04 s
          (0.53 s and 0.69 s the day before). Inside the slot, the last block against the
          last whose answer was back 0.7 s before the slot: 15.3% more summed, 11.8% at the
          median, a quarter of the slots under 5.4% and a quarter over 23.1% (the day before
          12.0%, 9.9%, 4.4%, 17.7%). So 0.3 s later is worth about three points of the bid.
          Against the taken blocks a relay lists (2,551 slots): ours 47% of the taken block at
          the median (44% the day before), 14% summed (20%; the summed figure follows a few
          large blocks).
          What it costs: in 26 slots the last block was refused for coming after the slot was
          over, 33 refusals, against three such refusals in the same hours the day before.
          Titan refused in 25 of the 26 and alone in 22, the 22 whose rounds' answers came
          1.15 s or more after the slot began; in the other four, back 0.76 to 0.93 s after
          it, Flashbots' relay refused, with others in three. The bids before them in those slots
          stood, and no slot went without a bid for it. In 40 slots of the first hour
          looked up (`reached.py`) the last of ours a relay lists reached it 0.63 s after the
          slot began, and the 21 taken bids with a time 1.31 s after. The hours differ one
          from another by about a point, so one hour could not have told this; the first hour
          alone showed no gain.
          Seen in these hours and not before: Titan's and Aestus' "block validation: submission
          for wrong slot. expected: N+1, got: N" for a late block (the feeder goes by when a refusal
          comes, not its words, and stopped for the slot as it should), the same with the
          numbers the other way round twice before a slot began, and "delivering payload:
          bid_slot: N+1, delivering: N" twice, one block each, the slot's other blocks taken.
          No block of ours was taken; the button was not pressed. Not tried: later than
          0.9 s, or stopping a round that cannot be back by about 1.1 s.
        - Found on the way: of the 0.21 s the guest takes over a round on Compute Engine, about
          0.16 s is its waiting for the relays' answers before it answers the feeder (0.05 s
          here, where the stand-in answers at once). Answering first and telling the relays'
          answers with the next round would make a round 0.2 s and not 0.35; it needs a new
          image and is not begun.
      - **The first hour of `03394a79…` at the relays** (23:53 UTC on 2026-11-26 to 00:53;
        `builder/tools/day.py`, `gap.py`): 300 slots, a bid in 295, five with no registration,
        none built and nothing sent; 5,795 blocks built, 5,166 sent, all judged valid; 5,388
        rounds went on; none late, none empty; 19 rounds a slot, a round 0.34 s (0.21 s of it
        asking the guest), the last bid 0.80 s before the slot; 14,339 answers, 13,174 of 200,
        1,164 of 202, one of 429. Against the taken blocks (255 slots a relay listed): 41.0%
        at the median, 29.8% summed, 89.6% at best. The feed began its next hour at 00:53:22
        on the feeder with the rule for wide transactions (item below).
      - **The whole record at the relays, 2026-11-24 18:30 to 11-26 23:48 UTC** (`day.py` on
        the 50 records): 15,991 slots, a bid in 13,028; 2,706 with no record, 201 with no
        registration, 54 built and nothing sent, two not built; 83,410 blocks sent, 83,377
        judged valid and 33 not judged; 262,063 answers (189,992 of 200, 71,707 of 202, 166
        of 400, 75 of 429, 68 of 500 or more, 55 of none); ten keys.
      - **A cold reader's 29 points on the report** (2026-11-27; a reader given the report
        and nothing else): the contradictions and the stale "image now running" are put
        right, what was buried has items of its own (no page rights beyond the hole under
        the stack; the relays read every block; the feeder sets the date certificates are
        judged at; what "Lean" means; how young the code is), and the numbers begin with what
        runs now and the record whole. The Numbers section is now of what runs, with the
        images' hours moved whole to a last section, "The record, image by image" (03:25
        UTC the same day). **Open from it: the three passages it found most tangled ("one
        slot in twenty", "a full pool, or one transaction", "built and nothing sent") are
        corrected and not yet made simple; and no second reader has read it since.**
      - **A second cold reader, of the reordered report** (2026-11-27 03:30 UTC; again given
        the report and nothing else): 25 points. Put right the same hour: two stale
        sentences on when it stops bidding; three figures for the old cut-off made one
        account; the opening now says the feeder can probe a sealed transaction and that
        relays see every block; what the guest answers the feeder for a block with a sealed
        transaction in it, and that one sealed without proofs runs on whatever state the
        feeder proves; the feeder's rules of today gathered under "What it does" (among them
        that no transaction is left out for whose it is); two items of "What is not done"
        cut to what holds now with their histories moved to the end; references and counts.
        **Open from it:**
        - Its verdict: it believes "far less inside the trust domain" and not "far less to
          trust" for a sender, because what the unmeasured feeder can learn of a sealed
          transaction by choosing the rest of the block has never been tried. It asks for
          that trial, by a party other than the feeder, with what the feeder recovered.
          **Accepted, 2026-11-27 (the owner's decision):** the report's claim is the narrow
          one. "The claim" now says in a paragraph of its own that it is about what is
          inside the trust domain and not about what a sender has to trust in all, and
          "What is not done" has the untried question as an item. The trial itself is not
          begun and is for someone other than the feeder.
        - Nothing says who wrote the code or how, which a reader weighing eleven days of
          TLS and TCP wants to know. The owner's decision, 2026-11-27: not added.
        - The relays' lists could bear out the 83,410 blocks if the ten keys the guest has
          had were listed with their hours. **Done, 2026-11-27:** all eleven keys, with the
          first and last slot bid under each, are in the report under "Check it yourself"
          (`builder/tools/keys.py`); one slot each of the first, ninth and last key was
          looked up at Flashbots' and Aestus' lists and found. The feed's records and the
          quotes of the ten earlier keys stay unpublished (the owner's decision).
        - The last section is in the order it was written, not of time. The report says
          THREAT_MODEL.md is right where the two differ, and does not say where they do.
          Not answered in it: what the console line tells the host, which parts of the
          runtime have proofs and of what, how much of Lean's own runtime is in the image.
      - **Ethereum's suites on the source of the image that runs** (2026-11-27 00:19 to
        00:24 UTC; `scripts/run-eest`, all eight, 24 at a time, at commit d80ba28's Lean):
        4,723 files of 4,723 pass (prague 2,341, osaka 2,333, bpo1 11, bpo2 11, the four
        changes of fork 11, 9, 4 and 3). The engine's fix, the receipts' root by this
        project's trie and the state root that writes without looking are all in what they ran.
      - **The feeder holds wide transactions back until a round has room for them**
        (2026-11-27; `builder/shadow`: `width_of`, `room_for`, `narrow`; `scripts/round-check`
        has its cases). The slow first rounds were of two kinds: transactions that touch
        hundreds of accounts, and, on the night of the 26th, several at once in the pool that
        each read about 1,100 storage slots of six accounts (8.9M gas, a tip of 0.001 gwei; 33
        of 8,129 transactions in 40 blocks; 6.6 MB of `eth_getProof`'s answer for one). A
        transaction's width is its accounts and a quarter of the slots it read, known from its
        last trace; 60 or less is always proposed (all but 1.3% of those 8,129 are under 150
        by accounts and slots together); the wider ones of a round share its room in the order
        proposed: 150 in a head's first round, then a hundred for each second left but the
        last; those already in the block take none. A first try that counted accounts alone
        did not act once in 40 slots (`/data/eth/shadow/wide25`), six of whose first rounds
        took 4.4 to 5.4 s over 8 MB. **With storage counted, 60 slots here**
        (`/data/eth/shadow/wide60`, 00:00 to 00:12 UTC): 2,985 rounds, all valid, a block sent
        in every slot, none empty or late; it held transactions back in twelve slots, seven
        from the first round of two of them, which then took 1.25 s and 1.14 s over 1.5 MB;
        no first round over 2.2 s. The held ones went in later in those two slots, and their
        blocks, at 47M gas, were then built from nothing every round: 11 and 4 rounds.
        The feed takes it up at its hourly start, 00:53 UTC. **Open: what it does at the
        relays (the count of slots built and nothing sent); whether such transactions, which
        pay next to nothing and cost the rounds after them, should go in at all.**
      - **On Compute Engine from 2026-11-26 19:15 to 23:48 UTC** (`evm-os` `b1f0683b…868877bc`,
        4,057,600 bytes, commit 224624c: headers checked once, a bid's message made a point by
        this project's arithmetic; in place of `a07875d4…`). **Its 1,000 slots here first**
        (`/data/eth/shadow/gate1000s`, on the twin `e9bf5a55…`, 15:48 to 19:08 UTC): a block sent
        in every slot but one, where the feeder asked for nothing because the block of the slot
        before came late ("the slot taken for empty has a block after all"); 14,082 rounds,
        14,075 blocks built and every one judged valid, six first rounds of a head fallen short
        of witness; 14 rounds a slot at the median where `a07875d4…` had 12, a round 0.51 s
        where 0.64, the guest 0.20 s of it where 0.31 (174 ms by its own count); the last
        block 0.92 s before the slot; none after it. Last rounds with nothing in them 20 and
        with fewer than the round before 46 (19 and 46 on the image before): that run began on
        the feeder's old rule for when to begin a round. The feed was stopped at 19:10:36 and
        started at 19:15:15; `run-fixtures tdx --at`: every answer the expected one and a bid
        signed by its key (`0xb46fe0fe…`); `scripts/gce-live` wrote `docs/live/` (challenge the
        hash of block 26501396) and said all five hold. First eight slots: a bid in each, 13
        rounds a slot, a round 0.52 s and the guest 0.36 s of it (0.76 and 0.56 on the image
        before), 101 blocks all judged valid.
      - **What `a07875d4…` did there, 15:19 to 19:10 UTC** (`builder/tools/day.py` on its four
        records): 1,155 slots, a bid sent in 1,144 (99.0%), the other 11 with no registration
        at any relay; 9,412 blocks built and 9,281 sent, all judged valid; none after its slot
        began; eight rounds a slot and the last bid 0.75 s before it at the median; 29,646
        answers, 22,252 of 200, 7,320 of 202, 70 of 429, one of 503, three of none. No
        "blacklisted address" refusal under the rule of 15:03.
      - **Ultrasound's relay says 429, and the feeder now keeps a pace for a relay that does**
        (2026-11-26; `may_post` in `builder/shadow`). The 70 came after 17:19, when rounds
        came down to 0.76 s: from a slot's seventh round on, to every other one. Such a relay
        is now posted to at most every 1.3 s (more each time it says so again) and in the
        slot's last round. Live from 19:15: one 429, which taught it, and then 26 rounds of
        the first eight slots held back from that relay and no 429. Told to the user at
        18:55 UTC; the feed was not stopped for it (under one answer in a hundred).
        **Open: whether a second or so of age at one relay matters; what the others' limits
        are is not known, none has said.**
      - **The image with the engine's fix and blocks that go on, in a trust domain: a round of
        0.18 s where 0.51** (2026-11-26; `evm-os` `6604855c…` (4,167,168 bytes) and the
        stand-in's twin `8a3f27fa…`, commit b4a1d2f, kept in `/data/eth/shadow/images/6604855c`;
        `check-secret-code tdx`, `stack-check tdx`, `run-fixtures tdx --limits --key` as they
        should be). *The same 74 requests, three times each way, turn about*
        (`scripts/dump-to-replay`, `/data/eth/shadow/going-on-replay`): built from nothing, 84
        ms a request at the median by the guest's count (108 on `b1f0683b…`, 240 on
        `a07875d4…`) and the same block as `b1f0683b…` builds in all 74; with the byte for
        going on, 34 ms, and 67 of the 74 went on. Of those 67 the console's division is 1 ms
        to read, 12 to the last transaction, 13 to end the block, 9 to sign. In eight of the
        74 the block that went on has one or two transactions fewer: they read what the
        witness does not prove, the proofs of that dump having been gathered for the order a
        block built from nothing runs them in (`build-why --on` says so of the same eight).
        *25 slots through the feeder with `--continues`* (`/data/eth/shadow/going25`): 757
        blocks, every one judged valid and everything proposed in each slot's last; 729 rounds
        went on, the 25 first of a head and three others were built from nothing; 32 rounds a
        slot where 14, a round 0.18 s (0.08 of tracing, 0.08 of proofs, 0.06 of the guest), the
        guest 28 ms by its own count for a round that went on (0.4 to read, 3.6 to the last
        transaction, 16.8 to end, 7.1 to sign) and 116 from nothing; 122 blocks kept back as
        paying no more than one already sent. Two slots had one round each, the head having
        come less than a second before the slot.
      - **That image was not the one to keep: it held 6 KB of code compiled in mathlib**
        (2026-11-26; commit d80ba28). Two tables keyed by numbers in `Build.runGoingOn` made
        Lean's compiler take hash-table code that modules of mathlib and proofwidgets hold
        ready. They are arrays now, `scripts/build-efi` refuses an image for relays with any
        such function beyond the three known, and the image is `evm-os` `03394a79…`
        (4,160,512 bytes; the stand-in's twin `c51beffc…`; `/data/eth/shadow/images/03394a79`),
        with every check and test of the item above run again on it.
      - **300 slots against that image on Compute Engine** (2026-11-26 19:59 to 20:59 UTC; a
        test trust domain `silo-going-test`, since deleted, fed from here with `--guest
        --continues --finishing 0.15` and neither `--live` nor `--guest-sends`;
        `/data/eth/shadow/gce-going`): a block in every slot, 3,363 of 3,364 rounds built and
        judged valid (one first round fallen short of witness), 3,024 rounds went on. A round
        0.30 s at the median (0.64 one in ten) where the image before it took 0.89 s in the
        same kind of run, the guest 0.14 s of it where 0.50; 12 rounds a slot, each block
        judged before the next round; the last block 0.82 s before the slot. Within a slot a
        transaction more in the block costs the guest 0.02 ms where it cost 1.5. **Three slots
        had one round and nothing in it**: their first round had 780 to 1,120 accounts to
        prove (transactions that touch hundreds each), 5 to 6 s of proofs with three feeders
        asking the one node at once, an 11 MB request, and no time left. The live feed sent
        nothing in one of the three for the same reason. That is the weakness the report has
        under "a full pool, or one transaction": **open, a feeder that holds such a
        transaction back from a head's first round.**
      - **The feeder could not keep up with its own checking** (2026-11-26; commit efcce1c).
        The first 1,000-slot run on `03394a79…`'s twin had no block in 5 of its first 93
        slots: the feeder checks each block's signature behind the rounds, a quarter second
        each, waits for that before the next head, and with 60 to 70 rounds a slot was late.
        It checks a signature now only when no other block is waiting, a slot's last always;
        every block is still judged by the node. The 1,000 slots were begun again with that
        at 20:19 UTC (`/data/eth/shadow/gate1000t`; the 99 slots before are in
        `gate1000t-first99`), and the item of 23:53 above has what they gave.
      - **The feeder asked for proofs five to a batch, and the node answers a batch one call
        after another** (2026-11-26; `builder/shadow`). Every round spent 0.22 s on proofs
        however few it needed: reth takes about 45 ms over an `eth_getProof` whatever is asked.
        Asked singly, all at once, 26 come back in 0.10 s. On the live feed the step went from
        0.27 s at the median to 0.12 s at its hourly start at 17:19 UTC, the blocks valid as
        before. The 1,000 slots under way began before it.
      - **The engine remembered a storage slot it could not read as an empty one** (found and
        put right 2026-11-26, `Fast/State.lean`; `THREAT_MODEL.md` has the whole of it). A
        transaction left out because the witness lacked a slot left that slot in the engine's
        world holding nothing, and an account it could not read and paid, as not there; a later
        transaction of the block reading the same place was told so. It is in every image so
        far, the one on Compute Engine (`b1f0683b…`) included, and wants a transaction
        whose proof is missing and another after it reading the same place: no block built
        wrong is known (every one was judged by a node), but nothing stood in the way of one.
        Found by the test of the next item, on block 26456390. The image on Compute Engine since
        23:53 UTC that day (`03394a79…`) has it.
      - **A block can go on from the block before** (2026-11-26; `Build.runGoingOn`, byte 2 of
        `JBLF2`; the guest's side only). The guest keeps the block it built as that stood after
        its last transaction, and a request for the same header that proposes the same
        transactions and more has only the new ones run. Of the 74 dumped requests 67 went on,
        and on a workstation those took 41 ms where building from nothing takes 73 (signing
        apart), then 31 with the two changes to the ending below. `build-test` and `bls-test`
        say what was checked. `builder/shadow-try` has the feeder's side (`--continues`: the
        byte, the block before proposed again first, no learned margin) and `--dump`;
        `scripts/dump-to-replay` makes a dump into requests to put to an image with byte 0 or
        2. All of what was open here is in the items above (the image, the dump put to it both
        ways, 25 slots, 1,000, Compute Engine), but for what the kept block takes of the heap.
      - **The ending of a block: the receipts' root by this project's trie, and a state root
        that writes without looking first** (2026-11-26; `Evm/Bridge.lean`). 9 ms to under
        one, and 18 ms to 15, a block, on a workstation. What is left of a round that goes on
        is mostly the state root, which is worked out from the parent's whole every time:
        about 75 µs for each account or slot the block changed, a third each for reading the
        nodes on the way down, writing, and hashing on the way up. Then **the state root goes
        on from the round before as the block does** (`Bridge.rootGoingOn`, `Bridge.Rooted`):
        only what is not as it was last written is written, and storage nothing was written to
        is not hashed again; the state's own trie is still hashed whole as far as it is open.
        The 67 requests that go on take about 20 ms each on a workstation with it (17 to 24 in
        three runs beside other work) where they took 31. And **the transactions' root** is
        worked out from the transactions' bytes as proposed, by the same trie
        (`Bridge.transactionsRoot`), for a request that may go on; Jaune's wrote each
        transaction out again from what it had decoded. Not done: hashes kept in the open
        trie, so that only what changed is hashed.
      - **Signing: the key times a point, four bits at a time** (2026-11-26;
        `Evm/Sign/Curve.lean`, `THREAT_MODEL.md` under *Time*). 4 ms where 8, on a
        workstation, with hashing the message at 4.4: a doubling by its own complete formula,
        and one addition for each four bits of one of sixteen multiples, every one of which is
        gone through and chosen by `Secret.select`. The C the compiler wrote was read for
        branches on the key; `check-secret-code` has not been run on an image with it.
      - **The console says how a request's time was divided** (2026-11-26; `Machine.buildWith`):
        reading, the transactions, ending, signing, for a request no sealed transaction was
        tried in. Not seen yet: no image has been built with it.
      - **On Compute Engine since 2026-11-26 15:18 UTC** (`evm-os` `a07875d4…174a38df`,
        4,045,312 bytes, built from commit 77d8cb4: the stack guard, what a request gave kept,
        the signers kept; in place of `93068517…`, which had run since 17:09 UTC on the 25th).
        The feed was stopped at 15:14:50 and started at 15:19:38 with `--keeps` (its service's
        command has it now); `run-fixtures tdx --at` against the new guest: every answer the
        expected one, and a bid signed by its key; `scripts/gce-live` wrote `docs/live/` for
        its keys (builder key `0xac318193…`, challenge the hash of block 26500225) and
        `scripts/gce-check` said all five hold; the door serves the new keys. Its first eight
        slots: a block in each, 53 of 54 rounds built and valid (one a first round fallen
        short), requests of 0.1 to 0.95 MB where everything would be 2.7 to 5.2 MB, 158
        answers from relays, all 200 or 202. `image.yml` built the same image from the commit
        `docs/live` names (run 45848335958). After 64 slots: a bid in each, nine rounds a
        slot at the median where the image before had seven, 526 of 528 blocks built and
        valid, 1,615 answers, all 200 or 202. Not yet: a day of its numbers.
    - Not done, and why: beginning the last round earlier by what the slow arrival costs (it
      would take 0.4 s of what is pending from every slot to save the one in twenty, and by the
      fees that become public in a slot's last seconds that loses more than it saves); sending
      throwaway bytes ahead of the request to open the window (it puts made-up requests to the
      live guest). Each round's entry in the feed's records carries the request's size and the
      guest's seconds from the run of 04:11 UTC on 2026-11-26, and from the run after it what
      Linux says of the connection's sending window before and after the request ("link").
    - **On this machine it was nearly every other slot**, with nothing slow in coming: in the
      thousand slots of 2026-11-25 (`/data/eth/shadow/gate1000o`) the last round held nothing in
      274 and fewer than the round before in 190 more, and those slots' last bid was 2.1 s
      before the slot at the median. The 0.82 s said of that run above is the median over all
      its slots and is right; it does not show this. The cause here is the feeder's own: the
      round waited for is begun when the round before says there is just time for it, and
      having waited it gathers more than that round did (0.47 s for 0.35 in one looked at), all
      of which comes out of what the guest is allowed: 246 ms at the median, a tenth under 118,
      where the round before had used 160 before its transactions ended.
    - **The feeder now begins that round sooner, by what it learns** (`early` in
      `builder/shadow`): six hundredths of a second more after a waited-for round in which
      fewer went in than in a round before it, four thousandths less after any other, never
      more than 0.6 s. Tried here on 59 slots (2026-11-26, blocks 26496925 on, a guest in a
      trust domain, `--live --hold`, nothing posted; every block judged valid): seven such
      rounds came out short (four with nothing, three with fewer) where it had been 46 in a
      hundred, none of them in the last fourteen slots; it had learned 0.25 s by then, and the
      last block was ready 1.0 s before the slot at the median where it was 0.83 in the first
      fifteen. `scripts/round-check` has the rule. Then a thousand slots here with it
      (`/data/eth/shadow/gate1000p`, 04:33 to 07:53 UTC on 2026-11-26, the same image as the
      thousand before, the stand-in for a relay): a bid in 998, 9,905 blocks sent and every one
      judged valid, none late; the last round held nothing in 36 slots and fewer than a round
      before in 29, which is 65 where it was 464; the margin was 0.11 s at the median and never
      over 0.36; and the last bid was 0.89 s before the slot at the median, where it was 0.82.
      On Compute Engine it changes nothing, as expected: one in sixteen is where the rule
      settles and the fault there is rarer. In the feed's first hour with it (05:11 UTC, 300
      slots, every block valid) the last round held nothing in 12 slots and fewer in 3, the
      margin was 0.04 s at the median and never over 0.14, and the last bid 0.86 s before the
      slot at the median.
  - [ ] **A proposer whose fee recipient spends in the block gets no bid, or too low a one**
    (found 2026-11-25, looking at why slot 15734425 had nine valid blocks of 15 to 72
    transactions, each counted as paying nothing and kept by the guest). `Evm.Build` counts a
    block's worth as the recipient's balance after it less its balance before, and the block's
    fees go to that account directly. The recipient there (`0x8aef3921…`, no code, 15,416 ETH,
    91,862 transactions sent) had one of its own in the pool, sending 0.06 ETH; the feeder
    proposed it, it went in, and the account ended lower than it began though the first block's
    fifteen transactions tipped it 0.0002 ETH. Checked on this box's node: the account's nonce
    and balance before and after block 26494472, and that transaction in our list. One slot of
    the 8,690 the feed's records on Compute Engine have rounds for had a block of five or more
    transactions paying nothing; slots where the recipient spent less than it was tipped, and
    the bid was only too low, were not looked for (the records did not keep the recipient; from the feed's run of
    01:12 UTC on 2026-11-26 each row has `fee_recipient` and, where that account sent any of
    the transactions proposed, `from_fee_recipient`, how many; run for four slots against a
    guest here before the feed took it up).
    Not done: leaving that account's transactions out in the feeder (a choice of whose
    transactions go in, which this builder has not made so far), or fees to an account of the
    guest's own and a last transaction signed in the guest that pays the proposer (new code
    inside, and that transaction's gas comes out of every bid).
  - Spent so far on Compute Engine for this: about ninety-nine dollars by 2026-12-09 17:00 UTC, about
    fifty-one of it in December (of
    the 500 a month agreed; reckoned from hours run, not read off a bill); the builder's machine
    is 23 cents an hour, about 170 dollars a month, and the door's about ten a month. A subnet (`silo-10-0-2`), a
    firewall rule for this machine's address alone (`silo-test-from-home`), a second network
    for a test machine beside the running one (`silo-test2`, its subnet and its rule), a few
    images and their disk files remain, which cost cents a month.
  - **The node, the beacon node and the feeder run in a virtual machine of their own since
    2026-12-05**: an ordinary VM on the feeding machine (24 processors, 64 GB, the node's data on
    a disk of its own), so that the machine itself runs nothing of the builder's. The guest on
    Compute Engine was not touched and its key is the same. Bidding stopped twice for it: from
    19:54:16 to 20:09:47 UTC while the node's data was copied, and from 20:30:59 to 20:37:35 UTC
    when programs in the VM began to crash. The VM had been shown the processor as the machine
    has it, shadow stacks included (`migratable='off'` in libvirt), and from 20:30:59 every
    program that ran on one of its 24 processors faulted on its shadow stack. With that feature
    hidden (`migratable='on'`) it has not happened again. Why that one processor began to fault
    was not found.
    The feeder was then slower there: 19 rounds a slot at the median against 27 on the machine
    itself, and 0.22 s of each round its own against 0.13 s. The node answered as fast in both,
    the network was the same, and so was `bid-verify`. `builder/shadow` hashes with Python's
    `Cryptodome` when it is installed and otherwise starts `openssl` once for every hash; the
    machine had the package (`python3-pycryptodome`) and the VM did not. Found by running the
    feeder against `evm-serve-min` in both places over the same 14 slots and noting every 10 ms
    where each was: 14.5 s in those `openssl` processes in the VM and none on the machine. With
    the package, the first 50 slots: 23.5 rounds a slot, 0.14 s of each round the feeder's own
    (0.21 s for the slowest tenth; the machine had 0.13 s and 0.20 s). `REPORT.md` now names the
    package where it says how to feed. For the comparison the feed ran on the machine itself
    again from 22:06 to 22:26 UTC, with seconds between. The old copies of the node's
    data on the machine were kept at first as the way back and deleted on 2026-12-07, once the
    copies in the VM had been compared with them. The way back is now a fresh sync.
  - **The image built from d2c8e46 runs on Compute Engine since 16:44 UTC on 2026-12-07**
    (`evm-os` `7f72e5f6…2edd99`, 3,197,440 bytes; bids under `0xb65948f6…f335f987` from slot
    15819839). It has what `main` had and the image of 2026-11-26 did not: the two rules for
    sealed transactions (`Build.inOrder`, `Fast.Allowance.mustSucceed`), Lean's library started
    for running only, which is the megabyte it is smaller by, and the shared loop that drives
    the card. The key before it, `0x96b099d9…928e3604`, bid in 75,691 of 77,033 slots from 23:53
    UTC on 2026-11-26 to 16:39:59 on 12-07: 1,658,597 blocks sent, each judged valid by the
    node, three of them taken by a proposer (26513991 paid for, 26532817 and 26569166 not).
    - Before it, on the image: `scripts/check-secret-code tdx`, `scripts/stack-check tdx`,
      `scripts/run-fixtures tdx --key`. Then 1,000 slots in TDX on this machine against the
      stand-in relay (its twin `fff4922e…`; 13:17 to 16:37 UTC, blocks 26578582 to 26579580;
      `/data/eth/shadow/gate1000u`): a block sent in 999 (the first slot was joined part way
      through), 37,281 rounds, 37,238 built and 43 answered with a witness that fell short
      (status 6), 32,293 sent, each judged valid by the node, signed, and answered 200 by the
      stand-in. The guest was started once. 39 rounds a slot, a round 0.21 s, 0.06 s of it the
      guest's. GitHub built the same file from that commit before the swap (run 47833878934 of
      `image.yml`, on a branch since deleted).
    - Not run before it: the hour on a second trust domain on Compute Engine that earlier images
      had. The project was at its limit of 32 processors, with machines that are not this
      work's, and a second machine was refused. In its place, on the builder's own machine once
      it had started with the new image and before the feed did: 15 slots with neither `--live`
      nor `--guest-sends`, 205 rounds, 204 built and judged valid, one status 6, the guest
      0.15 s of a round where the image before took 0.20 to 0.22 s.
    - The swap: the feed was stopped at 16:40:03 and started at 16:48:06 UTC. `scripts/gce-check`
      on the new quote: all five hold. The first 13 slots: a bid in 12 (one proposer was not
      registered), 202 blocks sent, each valid, 568 of 569 answers from relays 200 or 202.
    - Its first day, 16:48 UTC on the 7th to 16:46 on the 8th (24 records): a bid in 7,100 of
      7,191 slots (98.7%; in 89 no relay held a registration, one built for with nothing sent,
      one with no record), 162,093 blocks sent, each judged valid, 25 rounds a slot at the
      median, 157 of 448,474 posts to relays not answered 200 or 202 (102 of 400, 83 of those
      after the slot began; 24 of 429; five of 500 or more; 26 with no answer). No block taken.
    - Its second day, 16:46 UTC on the 8th to 16:44 on the 9th (24 records): a bid in 7,093 of
      7,193 slots (98.6%; in 96 no relay held a registration, four built for with nothing sent),
      149,787 blocks sent, each judged valid, 23 rounds a slot at the median, 206 of 416,322
      posts to relays not answered 200 or 202 (124 of 400, 56 of those after the slot began; 24
      of 429; five of 500 or more; 53 with no answer, eight of them one relay refusing the
      connection for five seconds). No block taken. Three of the four slots with nothing sent
      (15832969, 15832982, 15832993) were while Flashbots was left alone for 44 slots after
      answering 520, and nothing went to the other three relays in them; the fourth was the
      first slot of a record.
    - **The feed stopped itself at 17:45:36 UTC on 2026-12-09, and no bid has gone out since.**
      Flashbots' relay answered eleven posts of five seconds in slot 15834522 with status 400
      and the text of a request of its own that failed (`Post "http://validation:8080/sim":
      dial tcp 10.104.57.248:8080: connect: connection refused`). Our node judged each of
      those blocks valid, the other three relays took them, and Flashbots took every block
      of the four slots after. The feed counts a 400 a refusal and stops above one answer in
      twenty: 12 of 231 here (the eleven and one 429), in the first five slots of a record.
      The note it left is `STOPPED` in the feed's directory; starting again is for the owner
      (remove the note, start the service). Branch `relay-own-fault` has a change that leaves
      such a relay alone for ten minutes, as for 500 or more, and does not count the answer a
      refusal (`builder/shadow`, `builder/feed`; `scripts/round-check`, 90 cases; the feed's
      judgement over the record that stopped it: the old stops, the new does not). Not
      merged and not on the feeding machine: that waits for the owner's word too.
    - Not run before the swap: a sealed transaction through this image. Run after it, on the
      image's twin on this machine (under the two rules, below); not on Compute Engine.
  - **The firewall let more in than was meant, until 2026-11-25 18:30 UTC.** The project's
    `default` network has Google's own rules for ICMP and TCP 22 and 3389 from anywhere, and
    one of this project's for 8080; the running guest answered pings and refused those ports to
    anybody (`THREAT_MODEL.md`, where the port is reachable from). Found while reading the
    guest's console for the connection that was not made (the console, which
    `gcloud compute instances get-serial-port-output` gives, has a line for each request and
    shows the guest never saw that one; it has no times, so it says no more). Closed with a
    rule of lower number than Google's, `silo-test-deny-rest` (900, deny all, for the tag
    `silo-test`), and `silo-test-from-home` moved to 800. The feed went on through the change.
    The second network never had those rules. **The recipe makes both rules now**
    (`scripts/gce-wall TAG FROM`, which `scripts/gce-try` runs when it is given `SILO_GCE_FROM`,
    and which then lists every rule that can let anything reach a machine with that tag).
    **Run**, 2026-11-25 19:55 UTC: `gce-wall --show` on the running guest's tag (the feeder's
    rule, the door's, the deny) and on a tag with no rules (it lists Google's and fails); the
    two rules made twice for a new tag on `default`, the second time making nothing; then
    `gce-try` with `SILO_GCE_FROM` and a new tag on the second network, the builder's image:
    from the feeder's address the guest's port connected, a ping and TCP 22, 80 and 3389 got
    no answer. The machine, its image and those rules were removed afterwards. **Not run:**
    that last check on a `default` network, where Google's own rules are (the guest's address
    there is the running builder's); what shows the deny rule comes before them is the
    running guest, tried the same way when its rule was made.

## Ethereum block import, as a service (`evm/`)

An experiment: whether someone else's Lean, written for proofs and for Lean's own runtime, can be the service
on this OS. The Lean is Jaune, an executable specification of the EVM and of block validation with no
foreign code: upstream's `ba15f39` until 2026-11-20, and since then the branch `cluck` of `posix4e/jaune`,
four commits ahead of it (`evm/README.md`). The service takes a starting state, a genesis block and some blocks, and answers with
the tip hash and state root after importing them (`evm/README.md`).

On 2026-11-19 it ran three ways on one Intel machine under Linux 7.0.0-14-generic and QEMU 10.2.1: as a
process on Lean's runtime, as a process on the minimal runtime, and as an EFI guest in an Intel TDX trust
domain with the two TDVF patches in `boot/efi/`. The same guest built for development ran under QEMU's
emulated processor. No attestation was asked of it that day.

The requests are the Prague cases of five blockchain tests from `ethereum/tests` at `3129f16`. Each answer
was compared, byte for byte, with the fixture's own `lastblockhash` and the root of its `postState`. All
five agreed in all three places. Time is for the import alone:

| Fixture | Blocks | Gas used | Process, Lean's runtime | Process, minimal runtime | TDX guest |
|---|---:|---:|---:|---:|---:|
| highGasUsage | 11 | 0.23M | 47 ms | 146 ms | 112 ms |
| wallet2outOf3txsRevokeAndConfirmAgain | 8 | 1.7M | 43 ms | 115 ms | 89 ms |
| DelegateCallSpam | 1 | 8M | 451 ms | 575 ms | 439 ms |
| walletReorganizeOwners | 259 | 38M | 2.6 s | 4.7 s | 4.6 s |
| ShanghaiLove | 1 | 4.5M | 38.4 s | 38.9 s | 39.0 s |

The process columns were measured before the merge that brought the arithmetic proofs, the TDX column
after it. Under the emulated processor four of the five were run and agreed (56 s for the 259 blocks);
`ShanghaiLove` was not run there.

- A request with one byte changed inside its last block is answered with status 3 after seven of eight
  blocks, one with a byte changed in an account's balance with status 2, and one cut short with status 5,
  on both runtimes as processes. These three were not sent to a guest.
- The TDX image is 3 MB and came out byte for byte the same from two builds on that machine. The guest is up
  about four seconds after QEMU starts. The patched firmware built there has the SHA-256 recorded in the
  section above.
- `ShanghaiLove` is a replay of the 2016 attack that made cheap operations expensive for clients. It takes
  Jaune 39 seconds for 4.5M gas on either runtime, so the time a block takes is not bounded by its gas.
- The benchmark (`evm/Bench.lean`), minimal runtime against Lean's, over four runs of each whose times
  spread widely on a machine doing other work: 2.3 to 3.3 million simple opcodes a second against 3.4 to
  4.6; 256-bit `mulmod` 3.1 to 4.3 µs against 2.2 to 3.1; one bn254 pairing 2.1 to 2.9 s against 0.6 to 0.8;
  twenty `ecrecover` attempts 83 to 117 ms against 15 to 21; a 2048-bit `modexp` 79 to 112 ms against 2 to
  4. The big-number work is slower because the minimal runtime's arithmetic is Lean on 32-bit limbs where
  Lean's own runtime calls GMP. Both runtimes computed the same results every time.

On 2026-11-20 the TDX guest answered attested requests (`evm/Evm/Attest.lean`): the response, then a
TDREPORT whose REPORTDATA is the SHA-256 of a 32-byte challenge and the request, then the SHA-256 of the
response. This host's Intel QGS turned each report into a 5,243-byte version 4 quote.

- `evm/demo/test-verify.mjs`, under Node 25, checked three quotes with `evm/demo/verify.js`: the quote's
  signature, the quoting enclave's endorsement of the attestation key, that enclave's signer against Intel's
  published TD_QE identity, its report against the PCK certificate, the chain to Intel's SGX root key, the
  DEBUG attribute clear, and REPORTDATA against hashes computed by the client. It refused the same quote
  with one byte changed in each of eleven places and with the clock set to 2060. Intel's DCAP library was
  not run on these quotes: it is not installed on this host. TCB status and revocation were not checked.
- The three requests were a fixture as it is (status 0, the fixture's answer), with one bit changed in the
  state root its last block's header claims (status 3 after ten of eleven blocks), and with one bit changed
  in an account's starting balance (status 2).
- Two boots of the image with SHA-256 `9c694a30d3002158554911f3e142b754353af9b8aa99ebdf20ca3eddd4fed369`
  gave the same measurements: MRTD `d316047a…4188a7`, RTMR0 `32b983e0…09da10`, RTMR1 `85029e71…89f5e5`,
  RTMR2 and RTMR3 zero. Nobody has derived those from the image and firmware without booting them.
  A fresh clone of commit `4c3cf93` built the same image.
- The page (`evm/demo/`) ran the same checks in headless Chrome 154 at desktop and phone widths, and the
  five fixtures gave the fixture's answer through it. It has been served on loopback and, behind an HTTPS
  proxy, to the operator's private network; it has not faced the internet.

On 2026-11-20 the service answered about blocks of mainnet, as a process on Lean's own runtime, from a
witness instead of the state (`evm/Evm/Stateless.lean`, `evm/Evm/Trie.lean`). The witnesses came from reth
2.11.0 following mainnet on the same machine (`evm/witness/fetch`).

- 21 consecutive blocks, 26456375 to 26456395: 19 were answered valid with the block hash and state root
  the node reports, in 1.7 to 12.5 seconds each; the largest had 544 transactions and 45.6M gas. 2 were
  answered with status 6, the witness falling short of an account the block read. None was answered with
  a verdict the node disagrees with.
- `stateless-test`: every block of four fixtures (279 blocks), with a witness cut from the whole state,
  gets the answer the import with the whole state gives. For three of them every node, key and code of
  every block's witness was then left out in turn: of 1,143 shortened witnesses, 560 were answered with no
  verdict (status 6 or 8) and 583 with the same answer as before; none with a different one. A block whose
  header claims a wrong state root was answered invalid.
- That test found three ways a read went unrecorded and a wrong verdict came out, each now closed: Jaune
  dropped the read sets of every transaction before Amsterdam; nothing recorded what is read in preparing
  a transaction; and a payment to an account left out of the witness looked like the making of a new one.
- `trie-test`: 9,900 random writes and removals in five shapes of trie agree with Jaune's root, through
  whole and partial witnesses, with 14 malformed node encodings refused.
- The three stateless fixtures in `evm/fixtures/stateless/` get their answers as processes on both
  runtimes. In a TDX guest built from the same source (image SHA-256
  `78571353b486874dceff57fcd6527568079f985d7b1f4a157e2a623ba8fcaadc`) they and four of the whole-state
  fixtures got their answers too; the whole-state ones took 126 ms to 6.4 s there against 87 ms to 4.5 s
  the day before, on a machine now also running a node, and how much of that is the reads being recorded
  has not been separated out.
- Before the jump-destination check was replaced, one mainnet block ran for ten minutes without finishing,
  99.9% of it in Jaune's `noPushBefore`.

Later the same day the service answered about blocks of mainnet from inside the TDX guest.

- 100 consecutive blocks, 26458315 to 26458414 (66 to 625 transactions, 6.3M to 60.0M gas, requests of
  1.9 to 21.7 MB): as a process on Lean's own runtime, and then in the TDX guest (image SHA-256
  `62a005f3…db12309`, one boot, one after another), every one was answered valid with the block hash and
  state root the node reports. In the guest a block took 1.8 to 70.5 seconds, median 10.8, 4 of them
  under 3 seconds and 41 under 10; the request took a further 0.2 to 2.2 seconds to arrive, median 0.9.
  Two profiles of the service as a process were being taken on the same machine for part of that run.
- The 21 blocks above, in the guest: all valid, 2.7 to 36.6 seconds; and all valid again on the image
  this source builds (SHA-256 `aabff013…c43233e1`), which differs from the one the 100 were put to by
  the limit on what is held of unfinished requests. One mainnet block (the smallest, 1.9 MB) was put to
  the emulated guest and was valid, in 22 seconds. The two that had fallen short now
  have the address they lacked (`evm/witness/fetch` adds what the service says is missing and tries
  again; it had to for 4 of the 100).
- The guest's runtime, not the guest, is what is slow: as processes, three of those blocks took 26.0, 28.6
  and 13.0 seconds on the minimal runtime against 10.2, 10.9 and 4.4 on Lean's own, and 31.7, 36.6 and
  15.7 in the guest.
- Where the time goes, from a profile of the 21 blocks as a process on the minimal runtime (310 seconds in
  all): 40% in the final exponentiation and Frobenius maps of the bn254 pairing, which Jaune computes as
  plain powers in the extension field; 26% in recovering senders' addresses from signatures; 13% in
  checking jump destinations, a pass over the contract from its start for every jump; 11% in the rest of
  the interpreter; 4% in the witness and trie; 3% in the rest of the pairing; 2% in BLS12-381. Almost all
  of the first two is arithmetic on numbers of 254 and 256 bits, which the minimal runtime does in Lean
  on arrays of 32-bit limbs with a division for every reduction.
- A request arrives at about 8.5 MB a second. It was 5.5 before the wait for the network device to hand
  back a transmit buffer (`boot/efi/platform.c`) was preceded by asking for it again at once, which is
  what each acknowledgement was waiting on. A TCP window of 64 KiB instead of 8 changed nothing, before
  that or after, and was not kept.
- `scripts/run-fixtures tdx --limits`: a frame one byte over the 32 MiB accepted is closed; of two
  clients each part way through a request, the one that would take what is held past 40 MiB is closed;
  a fixture is answered afterwards.
- `ShanghaiLove`, which took 39 seconds when it was first run (above), takes 0.2 since the jump-destination
  check was replaced, on both runtimes and in the guest, with the same answer.
- Not tried: a request of the full 32 MiB (the largest was 21.7 MB, and as a process on the minimal
  runtime that block's peak was 183 MB of a heap that is 256 MiB in the guest); mainnet blocks on the
  emulated processor beyond the smallest of them; more than one boot; a build of the image from a fresh
  clone.

That evening the three largest items of that profile were taken off it, in this package's branch of Jaune
(`posix4e/jaune` at `6143c7b`): the bn254 pairing check makes one final exponentiation, by the split into
an easy and a hard part, where it made a plain power for every pair; the jump-destination check goes back
from the destination to a position that must start an instruction, where it walked the contract from its
start; and senders are recovered over a field of ten 26-bit limbs in machine words, where every
multiplication was a product and a division of big numbers.

- The 100 blocks as a process on the minimal runtime: median 10.4 seconds before, 7.6 with the first two
  changes, 3.65 with all three (mean 12.3 to 4.0, slowest 65 to 21). On Lean's own runtime: 5.4, 3.1,
  2.5. Every answer the node's at each step.
- The 100 blocks in the TDX guest (image SHA-256 `fa2bc573…25af4ef9`): all valid, 0.6 to 25.3 seconds,
  median 4.6 where it was 10.8, 21 under 3 seconds and 95 under 10. The 21 blocks: all valid, 1.0 to 9.8,
  median 3.9. The machine was building and testing other things for the whole of that run, so the guest
  may be faster than this says; it is not yet known to be.
- The test chains in the guest: `walletReorganizeOwners` 2.3 seconds where it was 5.6 (and about 3.1 on
  every run since, with no change between that would explain it; as a process it is 3.0 on every build
  after the first), `highGasUsage` 0.02 where it was 0.15.
- Each change was held to Jaune's own gates on the branch, none of which had been run there before: its
  Osaka (2,333 files), Prague (2,341) and BPO2 (11) suites of `tests@v21.0.2`, its 76 transition-tool
  cases, its curve oracle (596 cases, 23 of them now put to the new recovery), and its layering and
  hygiene checks. All pass. The hygiene check passes because the unproved jump check is now on its list
  of exceptions with the reasons, not because it was proved.
- `evm-test` compares the two substitutions with what they stand in for: 26,784 positions of made-up
  code, some of it all pushes so that the check has to give up looking back, and 3,000 made-up signatures,
  1,536 of which have a key.
- Then this package's own witness and trie code (`evm/Evm/Trie.lean`, `evm/Evm/Stateless.lean`): the
  32-byte words of a node are read where they lie, not cut out and made lists; the maps of hashes are
  ordered by comparing four machine words; and the state root after a block no longer joins the lists of
  accounts and of slots before and after and searches the result for repeats, which cost the square of
  what the witness held. In the TDX guest with that (image SHA-256 `44d221a2…eb6b8ff6`), on a machine
  doing nothing else but following the chain: the 100 blocks all valid, 0.4 to 24.5 seconds, median 3.9,
  29 under 3 seconds and 95 under 10; the 21 all valid, 0.8 to 6.9, median 2.6; `--limits` as before.
  One block put to the same guest five times among 35 others took 7.2, 7.8, 6.3, 8.3 and 6.2 seconds:
  no steady slowing as the guest serves, and a spread of a quarter that has not been explained.
- Then how Jaune's interpreter holds its state (`posix4e/jaune` at `69db932`, four more commits, each
  proved equal to what it replaces and held to the same gates). Every write to EVM memory was copying
  all of memory and freeing the copy it replaced: the loop that runs instructions kept the machine
  record through each step in order to read one field of it afterwards, and the wrappers around each
  instruction kept the state they had handed it, so the state always had two owners and nothing in it
  could be written where it lay. The loop now takes the record apart first and the wrappers have compiled
  forms that do the same. Two smaller changes went in with it (memory grows where it lies, and a
  polynomial division no longer inverts a leading coefficient of one), neither of which could be seen in
  the times on its own.
  - The 100 blocks as a process on the minimal runtime: median 2.58 seconds where it was 3.4, mean 3.0,
    slowest 21, 59 under 3 seconds. The worst block for memory went from 8.2 seconds to 4.4.
  - In the TDX guest (image SHA-256 `68228fdf…b6ac064c`), on a machine doing nothing else but following
    the chain, one run: the 100 blocks all valid, 0.4 to 19.0 seconds, **median 2.99**, mean 3.5, 51 under
    3 seconds and 99 under 10; the 21 all valid, 0.7 to 6.5, median 2.8; `--limits` as before. That is
    the line this was working towards, reached with nothing to spare and on one run.
- Where the time went before that last change, from a profile of 33 of the 100 blocks as a process on the minimal runtime:
  50% in the interpreter and the rest of Jaune, 18% in this package's own witness and trie code, 6% in
  sender recovery, 5% each in BLS12-381, keccak and the bn254 Miller loop, 3% in the bn254 final power,
  2% in the jump check. Counted another way, 35% of it is the minimal runtime allocating and freeing
  (issue #1), and 7% is one function of Jaune's that grows EVM memory an element at a time.

On 2026-11-21 the aim changed. It had been the check a relay makes of a builder's block. It is now the
builder: a block built inside the guest, bid for with a key that never leaves it, delivered by a relay and
landed on mainnet; and only after that a faster engine in place of Jaune. (What Flashbots itself keeps in a
trust domain is its builder, in a Linux machine; relays and mev-boost are not in one.)

The first piece of that is done: the guest builds a block (`evm/Evm/Build.lean`).

- The 21 mainnet blocks above, each built again from its own transactions in their order, as a process on
  both runtimes and in the TDX guest (image SHA-256 `c525a02d…3cc30138`): every one came out with the hash
  and the state root the chain has for it, which is every field of the header. In the guest that took 0.8
  to 8.4 seconds a block.
- The same blocks with their transactions ordered by what they pay, as a process: every block built was
  one `Evm.Stateless` accepts. Between 2 and 13 of each block's transactions were left out, 122 of 5,842
  in all: 51 because they carry blobs, and the other 71 for reasons not looked at one by one (rejected in
  the new order, or reading something the witness made for the old order does not prove).
- `build-test` on three test chains: built again as given, each is the block it was; a transaction proposed
  twice is left out the second time; and of 404 witnesses with one piece missing, 110 built nothing, 74
  built a smaller block, and none built a block the checker refuses.
- A witness for transactions that are not in a block yet can come from the node's proofs at the head:
  for everything one full block touched (545 accounts, 1,558 slots) reth answered in 0.8 to 1.2 seconds
  over 16 to 32 connections, 3 MB of nodes. Those proofs do not include the neighbour a trie needs when a
  slot is cleared and its branch collapses; about one transaction in nine clears a slot, and a block that
  needs such a node is answered with status 6.
- The arithmetic for a signing key is written (`evm/Evm/Sign/`), with no key yet and nothing calling it:
  BLS12-381 on fixed-width words, a secret deciding no branch. `bls-test`: 54,850 field operations against
  `Nat`, 242 sums of points against Jaune's, and the public keys and signatures of 23 keys byte for byte
  those `JauneConsensus` makes with the key as a number. The key's part of a signature takes 8 ms as a
  process on Lean's runtime; hashing the message to a point, which is public and still Jaune's, takes 29.
  What is and is not known about its timing is in `THREAT_MODEL.md`.
- **A hole in the checker, found by the builder, and closed.** The first blocks built from pending
  transactions were put to reth's own validator (below), and it refused one: the guest had run a
  transaction for less gas than the node did. The cause was in the checker as much as the builder. Before
  Amsterdam, Jaune records nothing of the account a contract calls, so an account the witness left out
  and that only a contract's call reached was taken for empty, unnoticed. One mainnet block (26456381)
  with each of 77 addresses left out of its witness in turn: the code as it stood answered "invalid" 32
  times, for a valid block. What was written above on 2026-11-20, that no shortened witness was answered
  wrongly, was true of the test chains it was run on and false of mainnet. Both reads are now recorded
  (`posix4e/jaune`, in the compiled form of `accessDelegation`, unproved and said to be), and
  `stateless-test real` and `build-test real` leave addresses out of real blocks' witnesses: 225 witnesses
  of three mainnet blocks, none answered wrongly, 216 with no verdict; 114 for the builder, every block
  built one the checker accepts with the whole witness.
- Building from pending transactions, in shadow (`evm/builder/shadow`): each slot the host takes pending
  transactions from reth's pool, has reth trace them and prove the state they touch at the parent block,
  puts them to the guest, and hands what is built to `flashbots_validateBuilderSubmissionV5` on the same
  node, which is the code relays run. Nothing is signed or sent. First runs, as a process: of 25 slots, 21
  built a block the node judged valid, each ready 6.6 to 9.7 seconds before its slot, and the randomness
  and withdrawals guessed for the slot were the next block's every time; the rest were slots lost to the
  host (the head moving under it) or a witness too short for the block as a whole.
- **The guest holds a key and signs bids** (`evm/Evm/Bid.lean`, `drawKey` in `evm/EfiMain.lean`). In the
  TDX guest (image SHA-256 `c7415c05…54f1913d`): the builder's key asked for twice was the same key; a
  bid for a block built from a fixture came back in 0.47 seconds signed by it, and `bid-verify`, outside,
  found the signature good by `JauneConsensus`'s verification; the fixtures and `--limits` as before.
  `bls-test`: a bid's root and domain are `JauneConsensus`'s, and a registration that a validator signed
  for a relay on mainnet verifies under the same domain, which is the evidence that a mainnet relay would
  read these signatures as it reads its validators'. `scripts/check-secret-code tdx`: in the image's own
  machine code the field's product, sum and reduction have no conditional jump and no division.
- **Bids for blocks built from pending transactions, in the guest, in shadow.** A first run of 182 slots
  (image `6f26eddb…6b5966`, no key yet): 177 built a block the node's validator judged valid, with the
  slot's randomness and withdrawals guessed right every time; 4 were lost to the node refusing a proof and
  1 to a transaction that creates a contract (since left out one at a time); one block was ready 1.7
  seconds before its slot and every other at least 2. The guest took 0.17 seconds at the median and 4.8 at
  the most. Blocks were small, a median of 0.85M gas, because little is pending in public.
- **What a win would cost.** Over 160 of those slots, the bid that won (relays' public data) was 0.0081 ETH
  at the median and the guest's would have been 0.00016: short by 0.0054 ETH or less in a quarter of
  slots, 0.0073 at the median, 0.0195 or less in three quarters, and 2.2 at the most.
- **A top-up, tried against the node's validator only.** `builder/shadow --top-up` puts a transaction from
  a wallet on the host in front of what is proposed. At first it was a transfer to itself with a large
  tip (four slots as a process with 0.001 ETH, each bid worth that much more, each block judged valid by
  the validator, which checks that the proposer is paid what the bid says). That one was a payment to
  whoever put it in a block, in any slot, for as long as its nonce was unused, and every relay sent a
  block would have held a copy. It is now a transaction that pays the block's fee recipient only in a
  block with the slot's number and the proposer's fee recipient, and reverts anywhere else, at the cost
  of its gas (53,892 on the node, at 2 gwei over the base fee). On the node: with the right number and
  recipient the recipient gained the amount, and with either wrong it reverted. Four slots as a process
  with 0.001 ETH: each bid was worth that much more and each block was judged valid. Nothing was sent to
  a relay and the wallet's balance did not change. What it does not close: someone who sees the block
  within its slot and builds another for the same proposer with the proposer as fee recipient could use
  it, which is a relay or its builder turning on a builder, and is what every builder trusts a relay not
  to do.
- **1,300 slots with the key in the guest, and the line not reached** (2026-11-21, TDX, image
  `df9f34be…74dc64fe`, one key throughout, 8M gas asked for). 1,045 slots built a block; the node's
  validator judged all 1,045 valid and none was refused, every one was signed and `bid-verify` found every
  signature good, and the slot's randomness and withdrawals were guessed right 1,043 times of 1,043. The
  longest run of valid, signed blocks each ready two seconds before its slot was 790, not 1,000, broken
  twice, and neither time by a wrong block:
  - One block (6.5M gas, 41 transactions) took the guest 9.3 seconds and came back 3.8 seconds after its
    slot began; its parent had arrived 5.8 seconds into its own slot. The guest's time for a block was 0.29
    seconds at the median, and over 2 seconds in 20 slots. Since then a request for a bid names the time it
    allows, and the guest ends the block with what is in it when that is up (`JBID2`; `Stage.finishWith`
    in `evm/Evm/Build.lean`): a slow block becomes a smaller one. The request that was slow was not kept,
    so what in it was slow is not known; the host now keeps any request that takes over 2 seconds.
  - For 255 slots in a row the guest built nothing, rightly: the chain replaced block 26461713 with
    another, the host went on sending the header it had kept under that number, and the guest refused
    headers that are no chain to the parent (status 5) until the stale one left the window of 255. The
    fault was the host's (`builder/shadow`), which now follows headers back from the head by parent hash.
    After it the last 188 slots were all valid, signed and in time.
  What a win would cost, again, over the 189 of these slots whose winning bid the relays' public data
  still gave: the winning bid 0.0099 ETH at the median, the guest's 0.0002; short by 0.0067 or less in a
  quarter of slots, 0.0097 at the median, 0.2746 at the most.
- **A second run, 789 slots, and the line again not reached** (2026-11-21, TDX, image `346c4ffd…61df038a`,
  with the time limit and the host following headers by parent hash; stopped by hand at 789 of 1,300 once
  it could no longer reach the line). 765 slots built a block: all 765 judged valid by the node's
  validator, all signed, none late (the closest was ready 3.1 seconds before its slot, the median 8.9),
  the slot's randomness and withdrawals right 764 times of 764. The guest took 0.24 seconds at the median
  and 2.51 at the most, over 2 seconds in 8 slots, whose requests are kept. 24 slots built nothing, and
  the longest run of good slots was 109: a transaction that stayed in the pool touches one contract
  (`0x06450dee…599a6fb8`) at more than 1,024 storage slots, the node proves at most 1,024 slots of an
  account in one call, and the host gave the slot up. The fault was the host's again; it now asks in
  pieces and joins them (`SHADOW_PROOF_KEYS`), checked by forcing pieces of 8 for eight slots in TDX, all
  valid. So in two runs 1,810 blocks were built, none wrong, and every break of the line but one late
  block was a slot with no block. **1,000 in a row has not been shown**, and it was decided on 2026-11-21
  to go to the relays without a third run: a slot with no block sends nothing, and no block is sent that
  the node's validator has not judged valid. What a win would cost, over 283 of these slots that one of
  the four relays delivered: the winning bid 0.0076 ETH at the median; a top-up of 0.01 ETH would have
  beaten it in 66% of them, 0.015 in 81%, 0.02 in 87%, 0.03 in 91%, 0.05 in 95%.
- **A dry run of what is to go live found the guest ended by its own large requests** (2026-11-21, 100
  slots in TDX with a report asked for each bid and the 0.02 ETH payment in each block, nothing sent). 97
  slots built a block, all valid and signed, the payment in every one built for a registered proposer.
  Three slots got no answer: each request was over 4 MB (the contract with over 1,024 slots again, now
  that the host can prove it), and with a report asked for the guest hashed it as a list of bytes, which
  the 256 MiB heap does not hold; the guest stopped and the host started another, with another key. The
  same requests without a report took under a second. The report's hash now walks the bytes where they
  lie (`Evm.Attest.sha256`, tested against Jaune's and the standard, not proved), and the three requests
  are answered with a report in about a second each in TDX (image `05169195…92fdac45`), the report's data
  checked against another SHA-256. Still so: a 21.7 MB block request with a report ends the guest (memory
  again: a report holds two more copies of the request); a guest out of memory stops instead of refusing;
  and after a slot nobody proposed the host builds for a slot already past (one such block here, empty and
  1.9 seconds late, which would not have been sent).
- **The payment cannot be made twice.** Every payment a run signs carries the transaction count the
  wallet had when the run began, and the run ends when the chain's count has moved, whether or not it saw
  its own block land; it also looks for its block at its number, not only as the head. Tried as a process
  against a stand-in relay with a stand-in for the node that reported the count moved: the run sent its
  bid and stopped at the next slot.
- **A block built in the guest is on mainnet** (2026-11-21 11:50:59 UTC). Block 26463293, slot 15703153,
  hash `0xb24cccb2e34a33014f6b0509ad980f7ae67d558e3a1a157e55602db5b509382b`, 20 transactions, 871,663
  gas, extra data `cluck`; built in the TDX guest (image `05169195…92fdac45`, commit `cf1ee2d`, tree
  clean) in 0.31 seconds and sent 7.1 seconds before its slot. The bid was signed by the key the guest drew
  at that start (`0xa5eaab83…e2dfc12c`), which went with the guest when the run ended. After a second
  dry run of 100 slots on that image (100 blocks, all valid and signed, the payment in each of the 91 for
  a registered proposer), the live run sent one bid in all: its first slot was built late (the first after
  a start, the parent 11.7 seconds old) and not sent; its second went to Flashbots, Ultra Sound, Aestus
  and Titan, each answered 200, and the proposer took it. Flashbots, Aestus and Titan list the block as
  delivered under the guest's key; Ultra Sound took the bid and lists no delivery for the slot. The bid
  was 0.02013 ETH, of which 0.02 was the payment (`0xd1b5a717…f2d130c7`, last in the block, 61,828 gas);
  the best bid from anyone else was 0.0076. The wallet went from 0.2881772635 to 0.2681681779 ETH: the
  0.02 and 0.0000090856 of gas, once, and the run stopped itself. The request, reply, report and quote
  are kept (`/data/eth/shadow/landed/`); `demo/test-built.mjs` finds the quote good, for that request and
  that reply, challenge the parent's hash, and refuses seven changed copies; `demo/built.html` shows it.
  What it does not show: that the builder can win a slot on what its block earns (it paid 0.02 to win
  0.0001 of fees), that it can do so twice, or anything about order privacy. Not looked at: the page in a
  real browser. Not done: the kept files are not published anywhere public. The chain had finalized the
  block by 12:06 UTC, with the same hash.
- **Sending bids, as it stood before the block above.** `builder/shadow --live --relays …` posts each
  bid to the relays named, and only a block the node's validator judged valid, signed, before its slot, to
  relays that hold the registration it was built for; it asks the guest for a report with each answer
  (the challenge is the parent's hash), stops at the first block built here that becomes the chain's
  head, and keeps the request, reply, report and quote for it. Tried as a process against a stand-in
  relay on the same machine: four slots, four bids posted in the builder API's shape, the stand-in's
  "payload attributes not yet known" answered by asking again. Then in a TDX guest with `--attest` and no
  relay: three slots, each bid with a report, and the last kept with the quote the host's quoting service
  made of it; `demo/test-built.mjs` found the quote good, for that request and that reply, with the
  parent's hash as its challenge, and refused the set with any one of seven bytes changed. `demo/built.html`
  is the page for it, run so far only against a stand-in for a browser. Not run: noticing a landed block,
  and any real relay. From the relays' documentation and code, read on
  2026-11-21: Flashbots, Ultra Sound, Aestus and Titan take bids from a key they have not seen (as
  low-priority, fully simulated); bloXroute wants a paid plan; a bid below a relay's floor is skipped, not
  refused, and Flashbots drops an empty block without saying so.
- Not done (1,000 slots in a row with a valid block ready in time has been, twice: below); a second
  landed block, or one that wins without a payment on top; the report that ties the key to the image has
  not been fetched by anything outside (the kept quote covers the reply, which holds the key, and is not
  published); the order privacy a builder in a trust domain is for: transactions still reach the guest in
  the clear, through the host.

**Order privacy** (begun and, as far as one block goes, done on 2026-11-21: mainnet block 26465583;
and on 2026-11-22 block 26470277, whose sealed transaction brought its own proofs
holds a transaction that was sealed to the guest, in a block the guest built and sent to four relays
itself, which the host carried and was never shown). The aim: a
transaction sealed to a key only the attested guest holds, built into a block the guest sends to the
relays itself over TLS, so that the host carries only ciphertext. What it will not hide, by its design:
which accounts and storage slots such a transaction touches (the host supplies the proofs), sizes and
times, and the block from the relay. Six stages:

- [x] **The pieces that handle secrets** (`evm/Tls/`): SHA-256 on machine words, HMAC and HKDF with TLS
  1.3's labelled expansion, ChaCha20, Poly1305 and the two as one sealed message, and X25519 on ten limbs
  of 26 and 25 bits with the OS's `Secret.select` for the ladder's swap. None of it puts a secret through
  `Nat`. `tls-test` holds each to OpenSSL (through Python's `cryptography` package) on cases drawn from a
  fixed seed (`Tls/vectors.txt`, made by `scripts/tls-vectors`): 148 messages for each of three hashes,
  54 HMACs, 80 HKDFs, 78 sealed messages and 78 Poly1305 tags of up to 16 KB, 120 X25519 exchanges and
  120 public keys; and to the examples printed in FIPS 180-4 and RFC 7748, the thousand-fold iteration
  among them; and a sealed message with any one of its 824 bits changed, or its key, nonce or the data
  beside it changed, opens 0 times of 828. `scripts/check-secret-code lib` counts the conditional jumps
  in the compiled field arithmetic: none in the carry or ChaCha20's quarter round, three or four in the
  rest, as in the signing key's field, where they are on reference counts. Reading the generated C found
  the ladder's "swap or not", first written as a comparison of two truth values, compiled to a branch
  on the key's bit; it is arithmetic on two words now, and that it reaches nothing but the select was
  read by hand, not checked by a tool. Poly1305's last carry was a question asked of a sum and is
  arithmetic too. The same cases pass on the minimal runtime (`scripts/build-min tls-test`). Not done:
  any timing measured for leaks; SHA-512 and SHA-384 are written and tested here but are for
  certificates, which are public.
- [x] **The pieces that only check certificates** (`evm/Tls/Rsa.lean`, `Ecdsa.lean`, `X509.lean`): RSA
  signatures in both paddings (PKCS #1 v1.5 for certificates, PSS with SHA-256 for a server's proof of its
  key), ECDSA on P-256 and P-384, a reader of certificates, and a walk up a chain to a root that was put
  in: each link signed by the next, the next allowed to sign, all in date at a time that is handed in,
  the first for the name asked (a `*` standing for one label). All of it is public, so the numbers are
  `Nat`s. `tls-test`, again against OpenSSL: 24 and 44 RSA signatures and 120 ECDSA, good ones and the
  same with a bit changed in the signature, the digest or the key, and PSS with a salt of another length
  refused; 36 chains made for the purpose (good; the root sent too; for another name; a star against two
  labels; before and after their dates; under another root; the middle missing, out of order, not
  allowed to sign, or run out; a signature or a signed byte changed); and the chains the four relays
  served on 2026-11-21, each against each of the five Let's Encrypt and Google roots in this machine's
  store, accepted under the root that issued it and for its own name and refused otherwise, 40 cases.
  Not done: revocation, which is not checked at all; name constraints, key usage and path length, which
  are not read; any certificate not shaped as these are (an RSA key under 2048 bits is refused, other
  curves and other hashes are refused). On the minimal runtime all of `tls-test` passes, in 4.3 s where
  the ordinary runtime takes 1.1 s; names are compared as bytes because that runtime has no changing of
  a string's letters.
- [x] **A TLS 1.3 client** (`evm/Tls/Client.lean`, with `Wire.lean` and `Http.lean`), 2026-11-21. A
  value and functions on it, with no connection of its own, as `Kernel/Net/Tcp.lean` is: bytes that
  arrived go in, bytes to send and data come out. One of everything (TLS 1.3, X25519, ChaCha20-Poly1305
  with SHA-256, the server proving its key by RSA-PSS or ECDSA, HTTP/1.1), nothing resumed, nothing sent
  early, and whatever is not provided for is a refusal that stays one. Held three ways:
  - `tls-test` on `Tls/handshakes.txt`, 100 whole conversations with a TLS 1.3 server written in Python
    for the purpose (`scripts/tls-handshakes`), which behaves in 27 of them and misbehaves in 73: a proof
    of its key that is changed, made with another key, made over the wrong words or in an algorithm that
    does not fit the key; no proof, or no certificate; a finishing word changed; certificates for another
    name, under another root, out of date or badly signed; another cipher, version, curve; a key exchange
    that gives nothing; records changed, swapped, repeated, in the clear, too long; data before the
    proof; keys changed in the middle of a record; and things going wrong after data has flowed. Each is
    given whole and again a few bytes at a time, the client's every byte must be what the Python expects,
    and a refusal must be for the reason meant. Six deliberate breakages of the client (the proof not
    checked, the finishing word not checked, certificates not checked, and three smaller) were each
    caught, by 11, 3, 14, 3, 1 and 1 conversations. That server is by the same hand as the client, so
    agreement on the good cases shows less than it seems to.
  - `scripts/tls-against-openssl`, against somebody else's: `openssl s_server` (3.5.5) on this machine
    with RSA, P-256 and P-384 certificates, 28 cases, all as they should be: 13 answered, among them
    files of 300,000 bytes, records of 512 bytes and padded ones; 15 refused for the right reason
    (another name, another root, out of date two ways, a signature changed, TLS 1.2 only, AES only,
    P-256 only, a client certificate demanded).
  - The four relays' public lists of coming proposers, fetched with it from this machine
    (`scripts/tls-get HOST /relay/v1/builder/validators`): Flashbots, Ultrasound, Aestus and Titan each
    answered with a list beginning at the same slot, in about 0.2 s; asked by a wrong name, or judged
    against the wrong roots, refused. Nothing of ours was sent.

  All of `tls-test` passes on the minimal runtime too, where a whole handshake with certificates checked
  takes about 4 ms with RSA and about 50 ms with ECDSA, the curves being on `Nat`. Not done or not there:
  a server that asks to begin again (refused); sessions resumed; a certificate from this side; telling
  the server why it was refused (the connection is just dropped); wiping a key's memory when it is
  dropped; any measurement of time; anything in the guest.
- [x] **Connections out from the guest**, 2026-11-21. The guest opens connections of its own, over TLS,
  to the relays named in its image and to nobody else.
  - `Evm/Relays.lean` and `Evm/Roots.lean`: which relays, and which roots are believed about them, are
    text in the image and so under its measurement. Two lists, two images. `evm-os` (`EfiMain.lean`)
    has the four real relays under Let's Encrypt's two roots and two of Google's, taken from this
    machine's store and written with their SHA-256s (`scripts/relay-roots`). `evm-os-shadow`
    (`EfiShadow.lean`) has one stand-in, `relay.test` at the host's own address, under a root whose key
    is printed in `scripts/standin.py`; it keeps nothing from anyone and has a measurement of its own.
  - `Evm/Outbound.lean`: one call out as a value, from a name to an answer: the name looked up, the way
    out found, TCP opened, TLS and the certificate, the question, the answer. Uses the OS's resolver,
    routes and `Endpoint.connect` as they were, with one addition to `Kernel/Net/Tcp.lean`: giving a
    connection up at once (`Endpoint.abort`, three checks in `net-tcp-test`).
  - `Evm/Machine.lean` is the loop, rewritten from `EfiMain.lean`: everything about the network is a
    value and functions on it, and the loop only reads frames, sends frames and runs requests. A request
    to build and bid looks at the network before each transaction, so a call out goes on while a block
    is built. The old checks pass on it in TDX (`run-fixtures tdx --limits --key`), and requests still
    arrive at 8.5 to 9 MB a second (blocks of 11 and 14 MB).
  - `Evm/Ask.lean`, a request `JASK1`: ask relay number N for a path with GET, judging its certificate
    at a time the sender names, and answer with what the relay said. The smallest thing that has the
    guest talk to a relay with nobody in between.
  - `scripts/run-ask`, the check. In a trust domain, with the shadow image and `openssl s_server` as
    the stand-in: the page fetched (40 ms, handshake and all), and refused or failed as it should be
    for a relay it does not have, a time before the roots were written, a path with a space, a time at
    which the certificate has run out, a certificate for another name, one under another root, and no
    server; the same with a report, whose 64 bytes are the hashes of the request and the answer. With
    the real image and `--live`: the four relays' public lists of coming proposers, fetched by the
    guest itself in 0.11 to 0.23 s each, name lookup to answer. QEMU wrote down every frame the guest
    sent or was sent (`SILO_NET_DUMP`, 629 of them in the live run): each was the host's own
    conversation with the service, a question about an Ethernet address, a name looked up, or a
    connection to a relay on which every byte was part of a TLS record (10 first messages in the clear,
    5 records that mean nothing, 90 sealed); the path asked for was in no frame but the host's own.
    With `--during=` a saved request to build: a question put just before a block that takes 2 seconds
    was answered 0.11 and 0.17 s later, where 0.04 s is usual.
  - The image built from `5f7b137` with a clean tree is `5964f7d0…914038b0` (the shadow image
    `bd021ba0…50f6fc70`); its RTMR1 is `83a7cd95…6ed16f01`, with MRTD and RTMR0 as before, the firmware
    being the same. The demo runs it since, and its page of measurements was recorded again from it.
  - What the carrier still sees, by design: the relay's name, twice (looked up in the clear, and in
    TLS's first message); the sizes and times of everything. What is not done: the part of a build
    before its first transaction and after its last does not look at the network, and for a small
    block that is most of it; a question cannot begin while another request runs; nothing is sent to
    a relay but GET for a page; at most eight connections, in and out together; the date is the
    sender's word (see `THREAT_MODEL.md`).
- [x] **The guest sends its blocks itself**, 2026-11-21, to a stand-in so far.
  - `Evm/Submit.lean` puts a built block and its bid into the builder API's request to submit a block,
    in SSZ, for Fulu: the layout of go-builder-client's `fulu.SubmitBlockRequest`, read from that
    library's source. It works on bytes (the built header as RLP, the proposed block as RLP, the
    places of what went in), with a reader of RLP of its own; no JSON is in the image.
  - `Evm/Send.lean`, a request `JSND1`: a request to build and bid, with which relays of the image's
    list to send to. The guest builds, signs, and posts to each over TLS
    (`POST /relay/v1/builder/blocks`, `application/octet-stream`, `Eth-Consensus-Version: fulu`), and
    answers when all have answered or been given up, with the bid's answer and what each relay said.
  - `builder/standin-relay`: a relay's stand-in, HTTPS on this machine under the stand-in's root, which
    takes the SSZ apart again and writes down what it found in the JSON form of the same request.
  - `builder/shadow --guest-sends`: each slot the guest (the shadow image, in TDX) posts its block to
    the stand-in, and what the stand-in took is laid beside the submission this program makes of the
    guest's answer, which is what was sent to real relays on 2026-11-21, and which the node's validator
    judges. 100 slots in a row (blocks 26465104 to 26465203): 100 built, 100 the same field for field,
    100 valid, 100 signed, the relay's answer 200 each time; submissions of 1.6 to 52 KB, sent and
    answered in 42 ms at the median and 59 at most; up to 4.7M gas and 90 transactions. That run was
    on the code before sealed transactions were added to it; on the code as it now is, 30 more
    (26465344 to 26465373): 30 the same, valid and signed.
  - `scripts/run-ask` has the same without a node: a block from a fixture built, bid for and posted,
    and what the stand-in took compared with what the guest's answer describes; a relay the image does
    not have, a time before the roots, and no relay listening.
  - Whether a real relay takes these bytes was not shown by any of that: the decoder they were tried
    on is by the same hand as the encoder, from the same reading of the layout. Four relays have since
    taken one (the live run, below). Blocks with blobs are not
    built, so the bundle of blobs is always empty. Sending is one segment at a time, as all of this
    TCP is; over QEMU's network that is not felt, and over a real one a large block would be slow.
- [x] **Sealed transactions**, 2026-11-21, against the stand-in.
  - `Tls/Hpke.lean`: HPKE (RFC 9180), base mode, X25519 with HKDF-SHA-256 and ChaCha20-Poly1305, as
    the standard has it so that anything that speaks it can seal to the guest. `tls-test` opens 37
    messages that OpenSSL's HPKE sealed (`scripts/hpke-vectors` calls `OSSL_HPKE_*` in libcrypto) and
    refuses 184 with a byte of something changed.
  - `Evm/Seal.lean`: the guest draws an X25519 key when it starts. `JSEK1` gives its public half, with
    a report when asked that way. `JSEA1` hands in a transaction sealed to it, with the last slot it
    may go in a block for; the answer is one byte. Up to 64 are kept, and half a megabyte, in memory,
    until their slot has passed.
  - A block built to be sent (`JSND1`, the fast engine's builder) tries them after the transactions
    the request proposes. If one goes in, the request's sender is not shown the block at all: with
    the chain's state in hand, a header or even the block's hash would let a guess at the hidden
    transaction be checked. It is told how many went in and what the relays said.
  - The witness: the sender of the request proves the state its own transactions read and cannot
    know what a sealed one reads. The engine now remembers everything a transaction lacked
    (`World.lacks`), the builder passes it out, and the answer lists it: accounts, and slots of their
    storage. The host proves those too and asks again. This is the leak that was said beforehand:
    which accounts and slots a sealed transaction touches, and nothing else of it.
  - `demo/seal.js` seals in a browser: X25519, HMAC and SHA-256 are the browser's, ChaCha20-Poly1305
    is written out. `scripts/seal-check` holds its cipher to node's (52 of 52) and has OpenSSL's HPKE
    open what it seals (5 of 5). `demo/seal.html`, served at `/seal`, asks the machine for its sealing
    key with a report, checks the quote as the first page does, and seals a transaction pasted into
    it; it sends nothing anywhere.
  - `builder/shadow --sealed`, the check, in TDX: this program, as somebody with a transaction, signs
    a transfer of nothing from the test wallet to itself, seals it with the page's script and hands
    it in; as the host it then asks for blocks as before. 40 slots in a row (26465305 to 26465344): in each,
    a block with the sealed transaction in it reached the stand-in, was judged valid by the node from
    the stand-in's copy, and carried a bid whose signature verifies from the bytes posted
    (`bid-verify --submission`). Ten transactions were sealed and handed in over the run, each kept;
    once the guest said it lacked the sender's account, and the block was asked for again with it
    proven. The transaction's bytes and the two numbers of its signature were looked for in every
    request and answer as it went, and found in none. Over 12 more slots (26465374 to 26465385) with
    three transactions, all three were looked for as well in every frame that crossed the guest's
    network (10.5 MB) and in its console, and found in none, where the sender's address, which the
    host is told, was found 12 times. (In the 40-slot run that last search was made for the last of
    the ten only.)
    The transaction was signed and went to the stand-in on this machine; it was never broadcast, and
    the stand-in's copy is deleted once read.
  - `scripts/run-ask`: what is sealed to the guest's key is kept; sealed to another key, changed,
    too short, or empty, it is not; a 59th transaction of 9,000 bytes is refused; in TDX the key
    comes with a report whose 64 bytes are the hashes of the request and of the key.
  - `demo/test-seal.mjs` does what the page does, against the running demo: the key's quote passes
    every step, is for this key and this request and not for another, and the measurements are the
    recorded ones.
  - The image built from `2d7a74f` with a clean tree is `a6fbc0d4…d3fc67e` (the shadow image
    `df9fa571…c8ebdaf5`), RTMR1 `00df554e…061a142a`; `run-fixtures tdx --limits --key`, `run-ask tdx`
    and `check-secret-code tdx` pass on it, and the demo runs it since, with the page at `/seal`.
  - The engine was changed for this (it keeps every lack, not the first), so Ethereum's own suites
    were put to it again (`scripts/run-eest`, all eight): 4,723 files of 4,723 pass, as before.
  - What is not hidden, and was not meant to be: the accounts and slots (above); the length of the
    transaction; that a block has a sealed transaction in it, and how many; when it was handed in.
    What is not done: a transaction is tried again in every block until its slot passes, and the
    guest does not know whether one of its blocks was taken; nothing of the transaction is checked
    when it is handed in, so rubbish fills the pool as well as transactions do; whoever asks for
    blocks decides which slots, up to the last one named, a sealed transaction is tried in, and can
    leave it out by never proving what it needs; Jaune's builder does not take sealed transactions;
    only one round of asking again happens per missing thing, so a transaction that reads much state
    takes several; nobody but this program has sealed to the guest.
- [x] **Live**, asked for and run on 2026-11-21, once. `builder/shadow --live --guest-sends --sealed
  --top-up 0.02 --top-up-priority 0 --wallet KEY.pem --relays` and the four relays, the image
  `a6fbc0d4…d3fc67e` in TDX (built from `2d7a74f`; the tree clean at `d04cee5`).
  - **Mainnet block 26465583** (slot 15705454, 19:31:11 UTC, hash `0x7e4a7ada…b4eb94a9`, extra data
    `cluck`, 20 transactions, 1.88M gas) was built by the fast engine's builder in the guest and posted
    by the guest itself, over its own TLS, to Flashbots, Ultrasound, Aestus and Titan, 7.3 s before the
    slot. All four answered 200. The proposer took it; Flashbots, Aestus and Titan list it as
    delivered under the guest's builder key, at 0.02067 ETH. It was finalized a quarter of an hour
    later.
  - Its last transaction is the one that was sealed: a transfer of nothing from the test wallet to
    itself, signed by this program as a sender, sealed to the guest's key with `demo/seal.js`, and
    handed in as 161 bytes. This program as the host never had it in a request, and was not shown the
    block: the answer was "one sealed transaction went in" and what the relays said. Its bytes and its
    signature's two numbers were looked for in every request and answer, in every frame that crossed
    the guest's network up to then (1.2 MB) and in the console, and were in none; the sender's address
    was, twice. The block was known for ours by the payment in it.
  - The transaction before it is the payment, 0.02 ETH to the proposer, proposed in the open as
    before. Spent: 0.02 ETH and 0.0000106 ETH of gas for the two, once.
  - What ties the block to the machine: the relays name the builder's key, and that key was asked for
    with a report two blocks earlier (the challenge is block 26465581's hash). The quote passes every
    step of `demo/verify.js`, is for that key and that request, and has the measurements recorded for
    the image. The same holds for the sealing key. Kept under `/data/eth/shadow/live2/`, not
    published.
  - What it was the first of, and how each went: real relays reading this SSZ (three had already read
    one a slot earlier and answered about its slot, not its shape; then four took one); a block sent
    with nothing judging it first; a block of the fast engine's sent anywhere and put in the chain.
  - What went wrong: the run began late in a slot, built an empty block for it with no time left and
    sent that after the slot had begun; three relays refused it as for a slot gone by. Nothing came
    of it, and a block that late is no longer sent.
  - What one block does not show: that it works twice; anything about a transaction that reads more
    than its sender's account; a sender other than this program; a relay that answers slowly. The
    host knew the sender's address, as it must. And the block is public now, as every block is: what
    was kept from the host was kept until then.

- [x] **A sealed transaction that brings its own proofs**, 2026-11-22, against the stand-in. The leak
  that was left: the host learned which accounts and slots a sealed transaction touched, because it
  was the host that proved them. Now the sender can prove them, and the host is asked nothing.
  - `Evm/Follow.lean`: the guest follows the chain. A request `JFOL1` shows it a block with the node's
    own witness for it; it checks the block with the fast engine and keeps the nodes the block wrote to
    the state's tries (`Bridge.rootAndNodes`; a block of mainnet writes 2.6 MB of them at the median
    and 5 MB at most, over 121 blocks). A proof of an account before a block, with what the block
    wrote, holds a proof of it after: each kept proof is walked again from each new root
    (`Trie.trail`, `Follow.forward`) and holds only the nodes on its own ways.
  - `Evm/Seal.lean`, a request `JSEA2`: a transaction sealed together with the accounts and slots it
    reads, the nodes that prove them at a block the sender names, and the contracts' codes. The block
    must be the newest the guest has checked or the one before it; the proofs are walked from there to the newest,
    which is also what shows they reach what they name.
  - A block built to be sent tries such a transaction only on the newest block the guest has checked.
    What it lacks is never said; if the block cannot be built with it, it is built again without it
    and that is not said either (`Bid.buildWith`, `Build.Request.loud`).
  - `scripts/seal-with-proofs` is the sender's side for anyone: given a signed transaction it asks a
    node what the transaction would touch (`eth_createAccessList`), for proofs of that
    (`eth_getProof`) and the codes, and seals with `demo/seal.js` (`sealWithProofs`).
  - `follow-test`, on saved blocks of mainnet in a row, takes each block's witness for proofs of what
    the block reads at the state before it, has the guest's code follow the block, and requires the
    proofs to come out good at the state after: walkable from the kept nodes alone, and the same as
    the next block's own witness wherever that proves the same thing. Over 100 blocks in a row
    (26458315 to 26458414): 99 sets of proofs carried across a block, of about a thousand accounts
    and tens of thousands of slots each; 871,606 values compared with the next block's witness, all
    the same; 9,180 accounts changed on the way; and where anything changed, the proofs did not come
    through without what the block wrote. A block was followed in 0.68 s at the median.
  - `builder/shadow --proofs`, in TDX: the host shows the guest every block; this program as the
    sender signs a deposit of nothing into the wrapped-ether contract (a call that runs a contract and
    reads one slot of it), has the tool gather proofs and seal, and hands it in. 40 slots in a row
    (26467165 to 26467204): 36 blocks built, all valid and signed (four slots were lost to this
    program's old trouble with tracing a large pool); in 29 the sealed transaction was in the block
    that reached the stand-in; the other 7 were blocks with no time left to put anything in, after
    this program had fallen behind. Ten transactions were sealed and handed in, each kept, five of
    them with proofs at the block before the newest, which the guest brought on; proofs with a node
    taken out, and proofs said to be at a block never shown, were refused. The tool found the slot by
    asking the node. Looked for in every request and answer, in every frame of the guest's network
    (329 MB) and on its console: the transactions and their signatures, and also the wallet's address,
    the slot's number, and where each lies in its trie. None was found; the contract's own address,
    which is public, was found 9,825 times.
  - With proofs that leave the slot out on purpose, five slots: handed in and kept, never built in,
    every block built and valid without it, nothing said of what it lacked, nothing found.
  - Unchanged in what was there before: Ethereum's suites, all eight, 4,723 files of 4,723;
    `run-fixtures tdx --limits --key`, `run-ask` in the emulator and in TDX (which now also tries
    what must be refused of a transaction with proofs), `check-secret-code tdx`. All of that again
    after the changes below. The image built from `8881e3a` with a clean tree is `6530fed8…3be510ff`
    (the shadow image `88e25fd0…abef3991`), RTMR1 `fe0727bc…33d3fc62`; the demo runs it. It is not
    the image that built block 26465583, which was `a6fbc0d4…`.
  - **Memory, found the hard way.** A longer run ended three times with the guest out of memory while
    checking a block. The runtime's allocator hands its one region out from the front and keeps a
    freed block for its own size only, large ones in powers of two; following the chain puts a request
    of 2 to 11 MB to the guest every slot where building had put 1 or 2, and the code that read a
    request under another name copied it twice. `scripts/follow-memory` puts saved blocks to the
    same code in one process on the guest's runtime and reports the most memory held: 381 MiB over
    40 blocks as it was; 257 with the copies gone (`Stateless.body`); 246 over 100 blocks with two
    blocks' nodes kept and not four. A single block with a 21.7 MB witness takes 198 MiB alone, so
    what is kept between blocks is the lesser part. The image's heap is now 512 MiB, not 256
    (`BOOT_HEAP_BYTES` in `scripts/build-efi`); the allocator is as it was. With that, 80 slots in a
    row in TDX (26467490 to 26467569) and the guest never stopped: 78 blocks built, all valid and
    signed; in 61 the sealed transaction was in the block at the stand-in; 15 had no time left; and
    once the node's own witness for a block fell short of what the guest's check wanted (status 6),
    the chain the guest follows broke there, and the transactions with proofs were dropped until the
    next was handed in two slots later. Twenty were sealed and handed in, ten with proofs at the
    block before the newest; nothing of them in 732 MB of frames. Then with this program gathering
    what the next block needs while the guest checks the last one, 50 slots (26467574 to 26467623):
    50 blocks valid and signed, the sealed transaction in 44, no time left in 6, the guest never
    stopped, nothing in 471 MB of frames.
  - What this costs: the host must show the guest every block (0.4 to 0.75 s to get the witness from
    the node, 2 to 11 MB to send, 0.2 to 2 s for the guest to check, 9 s seen once): about 3 s a slot
    at the median. Done one after the other that left no time to build in 15 slots of 78; with the
    host's own gathering done meanwhile, in 6 of 50. The sealed bytes are 16 KB where they were 161.
    And a heap of 512 MiB where 256 had done.
  - Two things the host was still told, and is not now. Whether a sealed transaction went in: the
    answer to a block that had any to try says only that, never how many went in, and nor does the
    console (`Send.hidden`). And how long the block the guest sent was: what goes to a relay is made
    up to a whole number of 16 KB inside TLS (`Client.writePadded`; a far end takes the padding off).
    The sealed bytes a sender hands in are made up to a whole number of 16 KB as well, with nodes
    that are nothing (`scripts/seal-with-proofs`).
  - What is still told, and what is not done: how long a block took to build
    (`THREAT_MODEL.md` says what can be made of that); the length of the sealed bytes to 16 KB. The
    guest cannot tell the real chain from a made-up one whose blocks are valid. A transaction that
    empties a slot can need a node its proofs do not hold (a neighbour's, when a branch of the trie
    folds up), and is then left out. Proofs are kept for the newest block only, so a block built on
    an older one does not get the transaction. (When this was written nothing with proofs had been
    sent to a real relay. One block has been since: next.)

- [x] **Live with proofs, from a second account**, asked for and run on 2026-11-22, once.
  `builder/shadow --live --proofs --top-up 0.02 --top-up-priority 0 --wallet KEY.pem --sender
  SECOND.pem --relays` and the four relays, the image `6530fed8…3be510ff` in TDX, the tree clean at
  `65ef8fc`.
  - Why a second account. With one wallet the payment that wins the slot, which everyone sees, comes
    from the same account as the sealed transaction, and the host proves that account for the
    payment's sake: looking for its address in what the host saw would find it. So a second key was
    made on the host, and 0.001 ETH moved to its address from the test wallet in block 26470261,
    before the guest was started. `--sender` signs the sealed transaction with it.
  - Tried first against the stand-in, ten slots, with the payment in each request and sent nowhere
    else: eight blocks with both transactions in, valid by the node and signed; two with no time
    left, empty. The second account's address in none of 108 MB of frames.
  - **Mainnet block 26470277** (slot 15710160, 11:12:23 UTC, hash `0x346e9070…e6f5281e`, extra data
    `cluck`, 5 transactions, 174,508 gas) was built in the guest and posted by the guest to Flashbots,
    Ultra Sound, Aestus and Titan, 5.5 s before the slot. All four answered 200. The proposer took
    it; Ultra Sound and Titan list it as delivered under the guest's builder key, at 0.020042 ETH,
    and Flashbots and Aestus list nothing for the slot. It was finalized within twenty minutes.
  - Its fourth transaction is the one that was sealed: a deposit of nothing into the wrapped-ether
    contract from the second account, which runs that contract's code and reads and writes one slot
    of its storage. It was handed in a slot earlier as 16,432 bytes: the transaction and 23 nodes
    proving all it reads at block 26470275, made up to 16 KB. The guest was shown block 26470276
    with the node's witness, checked it, brought the proofs on to it by itself, and built on it.
    The host was asked nothing about the account, the contract's slot or the code.
  - What the host had: the sealed bytes, and for the block an answer that says only that there were
    sealed transactions to try, and what the four relays said. Looked for in every request and
    answer, in every frame of the guest's network up to then (20 MB) and on its console: the
    transaction, the two numbers of its signature, the second account's address, the slot's number,
    and where each lies in its trie. None was found. The contract's address, which is public, was
    found 608 times. That the transaction was in the block was learned from the chain, when everyone
    could.
  - The last transaction is the payment, 0.02 ETH to the proposer, from the test wallet. The run was
    told to send a block only when the guest had taken the newest block, held a sealed transaction it
    had accepted and had time for it, so that the payment could not win a slot for a block without
    it. The slot before was such a one (the guest had just started; nothing was sent).
  - Spent, all of it once: 0.02 ETH to the proposer and 0.0000096 ETH of gas for the payment;
    0.0000047 ETH of gas to move 0.001 ETH to the second account; 0.000004 ETH of that for the
    sealed transaction's gas. The wallet holds 0.2271432116 ETH and the second account 0.000996028.
  - What ties the block to the machine: the relays name the builder's key, and that key and the
    sealing key were each asked for with a report two blocks earlier (the challenge is block
    26470275's hash). Both quotes pass every step of `demo/verify.js`, are for those keys and those
    requests, and have the measurements recorded for this image. Kept under
    `/data/eth/shadow/live3/`, not published.
  - What it was the first of: a transaction with proofs in a real block; the guest's following of
    the chain used for a block that counted; a submission made up to 16 KB read by real relays (four
    took it).
  - What one block does not show. It is one block, the second slot of the run. The transaction was
    this project's own and reads one slot. The sender and the host were one program on one machine
    playing two parts: what was searched is what the host's part handled, and the person at this
    machine had the second key all along. The transfer that funded the second account is public and
    ties it to the test wallet for anyone who looks. Nothing here tried a host that shows the guest a
    made-up chain. And the block is public now.
  - **A correction, found the same day.** The record above says the host was not told whether the
    sealed transaction went in. This machine did not tell it. The relays did, and tell anyone: all
    four list this bid with its hash, 174,508 gas, 5 transactions, 0.020042 ETH and the millisecond
    it arrived (`builder_blocks_received`, asked without a key). The host proposed four
    transactions and knows their gas, so the fifth and its gas were there to be read before the
    block was chosen. What the search showed still stands: the transaction's bytes, its signature,
    its sender and the slot it reads were in nothing the host handled. What does not stand, for any
    real relay, is that whether it went in, its gas and what it paid are kept from the host.
    `THREAT_MODEL.md` says what follows from that: a host that chooses the block's other
    transactions and reads the relays' lists can work out what a sealed transaction does to the
    state, by transactions of its own before and after it, and no rule of order in the guest stops
    it. Closing the last thing on the list above, how long a block takes to build, was begun on this
    and dropped: the relays' lists say more than the time does. Not tried, reasoned.

- [x] **A sealed transaction is tried first, and left out if it would fail**, 2026-12-04, in the source
  and its tests, and since 2026-12-07 in the image on Compute Engine. What a sender is promised was set against what a private endpoint
  such as Flashbots Protect promises (`THREAT_MODEL.md`, the example at its end), and two things were
  short of it. Where a sealed transaction went in a block was up to whoever asked for the block, by the
  rule it named and by what its own transactions paid; the machine's transactions are now tried before
  everything the request proposed, under either rule (`Build.inOrder`). And one that failed went in and
  paid; it is now undone whole and left out, and tried again in the next block
  (`Fast.Allowance.mustSucceed`).
  - Run, as processes: `build-test` (934 checks; with the first rule taken out 11 of them fail, with the
    second 4), `bls-test`, `evm-test`, `fast-word-test`, `fast-op-test`, `trie-test`, `stateless-test`,
    `bn254-test`.
  - In a trust domain, 2026-12-07: `builder/shadow --sealed` and `--proofs` on the stand-in's twin
    of the image built from d2c8e46 (`fff4922e…`), in TDX on this machine against the stand-in
    relay, a guest started for each run (`/data/eth/shadow/sealed-7f72`). `builder/shadow` now
    writes down where in the block the sealed transaction was (`sealed_at`, 0 for first).
    - `--sealed`, 20 slots (26579714 to 26579733): 18 blocks reached the stand-in, each judged
      valid by the node and signed, each with the sealed transaction first in it. In two slots
      the guest sent nothing, because the block paid the proposer nothing: the head had come 8.4
      and 7.6 s into its slot and a millisecond was left for transactions. A run of 20 slots
      before it (26579692 to 26579711), made before the place was written down: 20 blocks, each
      valid, signed and with the transaction in it.
    - `--proofs`, 20 slots (26579734 to 26579753): 19 blocks reached the stand-in, each valid and
      signed. The sealed transaction was in 15, first in each. The four without it, 26579749 to
      26579752: the guest could not take block 26579748 (the witness for it fell short, status
      06), so the transaction handed in next, with proofs at that block, was refused, and there
      was none to build in until the next was handed in. That one had proofs at the block before
      the newest, was kept, and was first in 26579753. Six were sealed and handed in, five kept.
    - `--sealed` with rounds all through the slot, as the feed on Compute Engine asks for them
      (`--continues --rebid --ready -0.9 --finishing 0.15 --relay-wait 1500`), 20 slots (26579755
      to 26579774): 247 rounds, 13 a slot. 232 blocks reached the stand-in, each valid and signed,
      each with the sealed transaction first in it. The guest kept back 15: 14 paid no more than
      one already sent for the slot, one paid nothing.
    - Looked for in every request and answer, in every frame of the guest's network (30, 19, 200
      and 68 MB) and on its console: each transaction and the two numbers of its signature, and
      with proofs also the wallet's address and what the transaction touches. None was found. The
      sender's address, which the host is told when there are no proofs, was found in frames;
      with proofs it was not, and the contract's address, which is public, was found 7,463 times.
    - The transactions were signed with the test wallet's key and went to the stand-in on this
      machine. None was broadcast.
    - One that would fail, 15 slots (26580063 to 26580077), `--sealed` with `SHADOW_SEALED_FAILS=1`,
      which is new: the transaction sealed is a withdrawal from the wrapped-ether contract of more
      than is there. Four were sealed and handed in, and each was kept. 14 blocks reached the
      stand-in, each valid and signed, and none held the sealed transaction (in the first slot
      nothing was sent: the block paid nothing). For the second slot the guest said three times
      what state it lacked, was given it, and then lacked nothing and still left the transaction
      out; in every slot after it lacked nothing. From outside that is all that tells "left out
      because it would fail" from "left out for want of state". The same search as above, over 18
      MB of frames: nothing found.
  - Not run: a sealed transaction that would fail and brings its own proofs. A sealed transaction
    through the guest on Compute Engine, which has both rules since 16:44 UTC on 2026-12-07 (under "On
    Google Cloud's trust domains"): its block would go to the relays.
  - What it does not do: stop whoever asks for blocks from working out what a sealed transaction did,
    from what it has run after it and what the relays list, and acting on that in a later block. That
    is trusted of the operator, as it is of any builder's. The paragraph above stands.
- [x] Run `builder/shadow --sealed` and `--proofs` on the images with both rules, in a trust domain:
  done on 2026-12-07 on this machine, as said above. One of the images is on Compute Engine since
  that day, and `REPORT.md` and the site say so.
- [x] A sealed transaction that would fail, handed to an image in a trust domain: left out of every
  block, 2026-12-07, as said above (`SHADOW_SEALED_FAILS=1`).

- [x] **Building all through the slot**, 2026-11-22, in shadow against the stand-in. Until now a slot
  got one block, built when the parent arrived: the moment the pool has just been emptied, nine
  seconds before the slot. `builder/shadow --rebid` goes on asking for blocks for the same slot, each
  from what is pending then, until one begun now could not be ended in time; a relay keeps a
  builder's newest. For the first runs below nothing in the image changed (`6530fed8…`).
  - What made a round short enough to be worth repeating, all in the host's program: what a head
    fixes is asked for once a head (the slot's inputs, what the block's own calls read, proofs already
    fetched, transactions' bytes); the two traces run at once; and the node is asked only for what
    became pending since the last round. Its whole pool is 20 MB of JSON, nearly all of it
    transactions that cannot run yet, and took 0.25 s a time. (reth's filter for pending
    transactions stopped answering after a poll or two, which cost a run of 50 slots that rebuilt
    the same block ten times; a new filter for every poll misses nothing.)
  - Run in TDX, 50 slots (26471154 to 26471203), `--ready 1 --finishing 0.8`: 336 blocks, 7 a slot at
    the median, a round 0.69 s (0.3 s the host's gathering, 0.4 to 0.6 s the guest). 334 judged valid
    by the node, signed, and the same at the stand-in as here; 2 rounds stopped at a witness that fell
    short (status 6) and sent nothing. The last block of a slot was ready 2.6 s before it and held 60
    transactions where the first held 11. It was worth 0.00149 ETH at the median where the first was
    worth 0.00011; over the 50 slots 0.084 ETH against 0.0092. Once in 286 a block was worth less
    than the one before it.
  - Against what proposers took, for the 44 of those slots a relay lists
    (`proposer_payload_delivered`, six relays asked): the taken block paid 0.00608 ETH at the median
    and held 170 to 375 transactions. Ours was 21% of it at the median, 63% at best, never more;
    summed, 8%. The first block of the slot, which is all that was built before, would have been 2%.
  - Where a round's time goes in the guest, measured as a process on the guest's runtime for a
    request of 1.3 MB: about 100 ms before the first transaction and after the last (reading the
    request, the witness, the state root), about 120 ms to sign, about 3 ms a transaction; and in TDX
    another 150 ms or so to take the request in over TCP that waits for each segment's
    acknowledgement. None of that has been worked on.
  - **How much speed can buy at all**, measured the same day by watching this node's pool for 51
    blocks and then looking at each block the chain got. A block held 242 transactions at the
    median, and 109 of them had ever been pending here before its slot: 41%. By what they paid over
    the base fee the ones seen were 37% of the block at the median, and 9% summed over the 51 blocks,
    because the transactions that pay most never appear in public. Seen at least 3 s before the slot
    (about where the last block is built now): 0.00201 ETH a block at the median; at least 1 s
    before: 0.00249; at any time before: 0.00273. So a builder with only what is public, however
    fast, gets about a third of a block's fees at the median and a tenth of the total, and building
    up to the slot's start instead of 2.6 s before it is worth a third more than now.
  - What is left out of what is public, measured over six slots (833 pending transactions):
    12% of them, paying 16% of the fees, empty a slot of storage and were never proposed, because
    the trie then needs a node beside the one emptied that `eth_getProof` does not give and reth
    as published has no call for (`debug_storageRangeAt` answers nothing, and there is no witness
    for a block not yet made). Mended below. 2% carry blobs and are not proposed either. Of those proposed, about one
    in ten is then left out by the guest.
  - **The guest keeps a block that pays no more than one it has sent** for the same slot on the same
    parent, once a relay has taken that one (`Evm/Machine.lean`, `send`): before this only the host's
    guess at the time kept a block cut short by the clock from taking a fuller one's place at the
    relay. Tried in TDX with one request put four ways: sent; the same again, kept; cut to nothing
    by the clock, kept; for the next slot, sent. The image with it is `86b4ec37…dc232908` (the shadow
    image `7e25571b…30ed84f9e`); `run-fixtures tdx --limits --key` and `check-secret-code tdx` pass
    on it. Then 25 slots with `--ready 0.5 --finishing 0.6`: 178 blocks, all valid, signed and the
    same at the stand-in; none paid less than one before it in its slot, so the rule never had to
    act; the last block of a slot was ready 1.7 s before it at the median, 1.3 s at the least, and
    was worth 0.0016 ETH at the median against 0.00011 for the first.
  - **Transactions that empty a slot go in**, since the node was given a call for what they need.
    reth 2.11.0 with 39 lines added (`evm/builder/reth-state-witness.patch`): `debug_stateWitness`
    takes changes to accounts and storage and a block, and answers with the trie nodes needed to
    apply them there, which is the node's own witness code with a door on it; where a slot set to
    zero leaves a branch with one child, that child is among them. Built here without the two
    features that want LLVM and m4, as the published binary is; the published binary is kept beside
    it. The node's limit on the gas one tracing request may hold was raised from 50M to 600M
    (`--rpc.gascap`), which a fuller list of pending transactions had begun to pass.
    `builder/shadow` asks for each emptied slot alone and for all those of an account together,
    once a head, and gives up emptying for a head on which the guest finds the witness short.
  - Run in TDX against the stand-in, 50 slots (26471540 on): 266 blocks, every one valid by the
    node, signed, and the same at the stand-in; no round without a block, and emptying never given
    up. Every pending transaction the node traced was proposed, 93 a block at the median where
    there had been 60, about 20 of them emptying a slot. The last block of a slot was worth
    0.00185 ETH at the median. Against the blocks proposers took in 43 of those slots: 25% at the
    median, 62% at best, 18% summed (21% and 8% over other slots before).
  - What it cost: a round is 1.0 s where it was 0.7 (0.4 s gathering, 0.7 s in the guest with half
    as many transactions again), so 6 rounds a slot and not 7, and the last block is ready 2.1 s
    before the slot and not 1.7.
  - **The last block of a slot is timed, not left to fall where it falls.** The host's program
    begins the last round that fits as late as it can, going by what the round before took, so
    that its block is at the relay half a second before the slot; and of an account already proven
    it asks the node only for the slots that are new. Run in TDX against the stand-in with a
    watcher on the node's pool beside it, 32 slots (`--ready 0.5 --finishing 0.25`): 188 blocks, all
    valid and signed; the last of a slot was ready 0.76 s before it at the median, 0.38 s at the
    least and never after, though one slot in ten still had its last block more than 2 s early.
    Of what the block the chain then took held that had been pending here at least 3 s before the
    slot, ours held 98% by fees at the median; at least 1 s before, 91% (85% summed); at any time
    before, 83%.
  - **Once in those 188 the guest found no room for a connection out** and the block went nowhere
    (the slot's later blocks did). The table held eight, in and out together, and at most two
    should have been in use; 650 sends one after another to the stand-in, small blocks and whole
    ones, did not bring it back, so what filled the table is not known. The table now holds 32
    (`Kernel/Net/Tcp.lean`), which four relays a round would have wanted anyway, and the refusal
    says what the table held, for the next time. The image with that is `269831de…308c1358d` (the
    shadow image `3022eafc…353fb4d39`); `net-tcp-test`, `check-secret-code tdx` and `run-fixtures tdx
    --limits --key` pass on it.
  - **A first try at 1,000 slots was stopped at 159**, with every block valid and two things wrong.
    Three slots had their last block at the stand-in after the slot began (by 0.2 to 2.5 s): one
    because the parent itself came 11 s into its slot, two because the request took half a second
    longer to reach the guest than the round before. And in one slot seven rounds in a row built
    nothing (status 6), and once more in another: a transaction had taken an account out of the
    state altogether (it held a balance and nothing else, and a contract made at its address swept
    it and destroyed itself), the trie of accounts folded up there, and nobody had the node beside
    it. `/data/eth/shadow/tools/lacking.py` finds where a node the guest lacked hangs.
  - Mended, in the host's program: an account the trace shows removed is asked about as an emptied
    slot is; and when the guest finds the witness short all the same, the node it names is found in
    the witness as some node's child and asked of the node by a made-up hashed key that lies under
    it, to go into every later request on that head (`mend`). A block that would be late is not
    sent, live or not. Hashes are made in this process and not by starting `openssl` for each.
  - Mended, in the guest: the time allowed for transactions is counted from when the request's
    first bytes came and not its last (`Evm/Machine.lean`), so a request that is slow on the way in
    makes a smaller block, which the rule above then keeps back if it pays no more, and not a late
    one. The image with that is `c7fe6fb4…c36c19fa` (the shadow image `bf9c0d04…b13b7a1a`);
    `check-secret-code tdx` and `run-fixtures tdx --limits --key` pass on it. 40 slots on it: 252
    blocks sent, all valid, signed and the same at the stand-in; none after its slot began; the
    last of a slot 0.58 s before it at the median and 0.48 s at the least; 92% of what was public a
    second before the slot, by fees, at the median.
  - **An hour of bids to the four real relays, with no payment**, asked for and run on 2026-11-22
    (17:07 to 18:08 UTC, slots 15711932 on): `builder/shadow --live --guest-sends --rebid --ready
    0.7 --finishing 0.25 --relay-wait 1500 --relays` and the four, the image `c7fe6fb4…c36c19fa` in
    TDX, the tree clean at `d372852`. Nothing was paid and nothing could be: no wallet was given.
    - 300 slots. In 8 no relay of the four held the proposer's registration and nothing was sent.
      In the other 292 the guest built 1,438 blocks and sent 1,432 of them itself (it kept 6 that
      paid no more than one already sent), five a slot at the median.
    - Every block sent was judged valid afterwards by this node's validator, the code the relays
      run, and every signature checked.
    - The relays answered 4,592 times: 200 to 3,127; 202, "accepted bid below floor, skipped
      validation", to 1,462 (Flashbots and Ultra Sound say that of a bid under the best they hold
      and do not go on to check it); and to 3 nothing within the 1.5 s allowed. No relay refused a
      block. Flashbots, Ultra Sound and Aestus list the bids under the guest's builder key.
    - The last bid of a slot was answered 0.82 s before the slot at the median. One of the 1,432
      was answered 0.63 s after its slot had begun: its parent came 9.9 s into its own slot and the
      one round there was time for took 2.7 s.
    - No block of ours was chosen, and none was expected to be. Against the blocks proposers took
      in 253 of the slots: ours paid 0.0020 ETH at the median and theirs 0.0059; ours was 34% of
      theirs at the median, 75% at best, never more; summed, 0.55 ETH against 2.26.
    - Of what the taken block held that had been pending here at least a second before the slot,
      ours held 89% by fees at the median (84% summed); at least 3 s before, 98%.
    - What it does not show: a relay's own check of the blocks it answered 202 to; anything about
      a sealed transaction (none was handed in); more than an hour; a relay that answers slowly
      for long. Kept under `/data/eth/shadow/live4/`, not published.
  - **A second try at 1,000 slots, on the image that did the live hour, was stopped at 312**: 2,040
    blocks sent, every one valid, signed and the same at the stand-in, no round without a block,
    and one block 0.36 s late. Its time for transactions ran out while one long transaction was
    running (the clock is looked at between transactions, not within one), and the block was ended
    a second after. The guest now keeps a block it ends more than half a second after its time was
    up (`Send.grace`), as it keeps one that pays no more. The image with that is
    `91aa389b…38485b475` (the shadow image `e688e930…7c0f3268`); `check-secret-code tdx` and
    `run-fixtures tdx --limits --key` pass on it, and 22 slots against the stand-in: 157 blocks,
    all valid, none late.
  - **1,000 slots in a row**, 2026-11-22, 19:56 to 23:16 UTC, blocks 26472890 to 26473889, in TDX
    against the stand-in, on the image `91aa389b…38485b475` with the tree clean at `eb75166`:
    `builder/shadow --guest-sends --rebid --frames --ready 0.5 --finishing 0.25 --slots 1000`, a
    watcher of the node's pool beside it, and every frame of the guest's network written down
    (41 GB).
    - The guest was never restarted. It built 6,666 blocks and sent 6,532 of them; it kept 126
      that paid no more than one already sent, 7 that it ended too long after their time, and 1
      for a slot with no time left at all.
    - Every block sent was judged valid by the node's validator and its signature checked. 6,531
      were at the stand-in as this program makes them from the guest's answer. One never arrived
      (next point).
    - No block reached the stand-in after its slot had begun. The last block of a slot was there
      0.65 s before the slot at the median; one slot in ten had its last more than 2.4 s before.
    - 998 slots had a block sent. The two without: the first of the run, whose parent came 0.3 s
      before the slot it was the parent for; and one whose parent came 6.2 s into its slot with
      a request of 19 MB behind it, which took 3 s to gather and 3 s to reach the guest.
    - **The one that never arrived**, explained by the frames: the guest asked to open the
      connection, asked again after one second and after three, as it should, and the host
      answered only then, as the guest's three seconds for the relay ran out. The host is QEMU's
      network, this machine's kernel and the stand-in, a small Python server; which of them sat
      on it is not known. Not the guest.
    - No transaction emptied a slot or removed an account without the witness holding what that
      needs (the mending after the fact never had to act), and nothing was given up.
    - Against the blocks proposers took in 864 of the slots: ours paid 0.00155 ETH at the median
      and theirs 0.00556; ours was 29% of theirs at the median, 81% at best, never more; summed,
      1.46 ETH against 7.63 (19%). Of what the taken block held that had been pending here at
      least a second before the slot, ours held 92% by fees at the median (85% summed); at least
      3 s before, 99%.
  - **The image now, which is not that one.** The frames also showed the guest closing every
    connection out a second late (above, "A fault in closing"). With that mended the image is
    `9dbd42e7…d731193c` (the shadow image `e69be3b1…c1284e23`); `net-tcp-test`,
    `check-secret-code tdx` and `run-fixtures tdx --limits --key` pass on it, and 60 slots against
    the stand-in: 349 blocks sent, all valid, signed and the same there, none late, and the
    guest's FIN 1.9 ms after the relay's at the median where it had been 1,017 ms. The 1,000 slots
    and the hour at real relays were run on the images before it.
  - **1,000 slots in a row on the image as it now is**, 2026-11-22 23:35 to 2026-11-23 02:56
    UTC, blocks 26473983 to 26474981, in TDX against the stand-in, image `9dbd42e7…d731193c`,
    the same command and a watcher of the node's pool beside it (frames not kept this time).
    - The guest was never restarted. It built 6,460 blocks and sent 6,327; it kept 129 that paid
      no more than one already sent and 4 that it ended too long after their time.
    - Every block sent was judged valid and its signature checked; 6,326 were at the stand-in as
      made from the guest's answer. One was not answered in the guest's three seconds (02:21:43
      UTC, the second of two rounds for its slot, the first of which was there): the same once
      in some six thousand as the run before, and nothing else was running on the machine then
      that had not been all along.
    - None reached the stand-in after its slot had begun. The last block of a slot was there
      0.64 s before the slot at the median; one slot in ten had its last more than 2.4 s before.
    - Every one of the 1,000 slots had a block sent. Nothing was mended and nothing given up.
    - Against the blocks proposers took in 874 of the slots: ours paid 0.00134 ETH at the median
      and theirs 0.00492; ours was 27% of theirs at the median, 83% at best, never more; summed,
      1.29 ETH against 7.47 (17%). Of what the taken block held that had been pending here at
      least a second before the slot, ours held 90% by fees at the median (84% summed); at least
      3 s before, 99% (94%).
    - The machine was not otherwise idle for it: from 00:20 on, load tests of the trial TCP ran
      beside it on up to eight cores (above, "Connections a second").
    - Rebuilt after the changes under `boot/efi` for the card driver, the image is the same,
      byte for byte.
  - **Where a round's time went, and a third of it taken back** (2026-11-23). In the 1,000 slots
    above the host waited 0.75 s at the median for the guest's answer to a request of 2.3 MB, of
    which the guest's own account of its work is 0.31 s: the rest was mostly the request arriving,
    at about six megabytes a second. Three things were tried, 25 slots each against the stand-in in
    TDX (`/data/eth/shadow/tools/intake.py` reads them):

    | | asking the guest, median | a whole round | rounds a slot |
    |---|---|---|---|
    | as it was (1,000 slots) | 0.75 s | 1.07 s | 7 |
    | the runtime's copy made fast (`rt/bare/libc.c`) | 0.72 s | 1.04 s | 7 |
    | and frames from this project's own card driver | 0.54 s | 0.90 s | 8 |
    | and no sleeping between a request's frames | 0.45 s | 0.78 s | 8 |

    The copy was not it. The firmware's driver hands over one frame a call and tells the host of
    each; `Kernel/Net/Wire.lean` now gives the service its frames from `Kernel/Net/VirtioNet.lean`
    (the driver written for the trial TCP), the system's TCP unchanged above it. And the service
    slept a millisecond of the firmware's whenever no frame was there, which between the frames of
    a request was often. In the last 25 slots 205 blocks were sent, all valid, signed and the same
    at the stand-in, none late. With one line more on the console (how long each request took to
    arrive: 12 ms at the median for 1.7 MB in twelve slots more, where it had been some 400) the
    images are `9cba036e…533321d7` and, for shadow runs, `ce2638bb…7e5dcfec`; `check-secret-code tdx`, `run-fixtures tdx --limits --key`,
    `run-fixtures dev --limits`, the hosted tests and `scripts/test-efi` in both profiles pass.
    - **1,000 slots in a row on this image**, 2026-11-23 20:42 to 2026-11-24 00:03 UTC, blocks
      26480298 to 26481296, in TDX against the stand-in: every slot with a block; 7,635 blocks sent
      of 7,782 built (144 kept for paying no more than one sent, 2 ended too late, 1 round built
      none), all valid and signed, none after its slot began; 7,633 the same at the stand-in and 2
      unanswered in three seconds, as before. Eight rounds a slot at the median, a round 0.83 s,
      asking the guest 0.53 s for a request of 2.5 MB. Against the blocks proposers took in 875 of
      the slots: ours 29% of theirs at the median, 93% at best, never more; of what theirs held that
      was public a second before the slot, ours held 94% by fees at the median (91% summed), and
      half a second before, 90%. The run before held 90% and 86%.
    - **An hour of bids at the four relays, unpaid, on it** (2026-11-24 00:04 to 01:05 UTC, 300
      slots, blocks 26481300 to 26481600; `/data/eth/shadow/live5/`). 2,029 bids sent by the guest
      where the hour before sent 1,432; all judged valid here; none answered after its slot began,
      the last of a slot 0.82 s before it at the median. The relays answered 200 or 202 to all but
      four: two "zero value block" and one "zero value bid" (a block that paid nothing was sent,
      which should not be), and one "unknown parent hash" (the relay had not the parent yet). None
      was taken by a proposer. Against the taken blocks in 253 slots: ours 18% of theirs at the
      median and 4.5% summed, in an hour when theirs were worth twice what they were the night
      before; 92% by fees of what was public a second before.
      (That 253 slots had a figure here and in the hour of 2026-11-22 above is chance: `gap.py`
      run again on both logs on 2026-11-25 gives 253 of 300 there and 253 of 297 here, with
      the figures as written.)
    - Still 0.17 s a round outside the guest's work at the median. Not looked into: QEMU's own
      network, which the builder's guest is still behind (the trial TCP was measured on the
      kernel's and on a poller); how often the guest tells the host of a frame it sends.
  - **How much of compiled Lean is Lean's header, measured** (2026-11-25; a reader of `REPORT.md`
    asked). Lean's compiler writes C that calls small functions of `lean/lean.h`, and the C
    compiler puts them inside the caller; `scripts/image-inventory` counts all of it as the Lean
    package's. `evm/scripts/header-share` compiles the 94 modules of the running image
    (`93068517…b31e1372`) again with line numbers, links them with the image's other objects, and
    adds up bytes by the file each instruction's line is in. Of 2,527,478 bytes of code:
    1,797,577 (71.1%) of the header, 292,913 (11.6%) of the module's own C, 436,988 (17.3%) with
    no line. By package: the builder 1,389,111 bytes, 70.6% of the header; Jaune 768,732, 72.6%;
    the OS 369,635, 69.9%. Of the header's bytes, eight functions that count references are
    930,684 (`lean_dec_ref` alone 400,621, `lean_inc_ref_n` 173,194); `lean_obj_once`, which
    reads a module's constant, 128,210. With line numbers 8 of 3,402 functions came out
    another size, 14 bytes more between them, so what was measured is not byte for byte the
    image. **Not done:** the same for Lean's own library (a third of the image), which comes
    compiled without line numbers; any reading of the header itself. **What follows from it,
    not acted on:** the count of references is over a third of the code compiled here, and
    it is C by hand, in the toolchain, with nothing here checking it.
  - **The count below was wrong about the image's size, and is put right** (2026-11-24, found by a
    reader set to check `REPORT.md` against the repository). `scripts/image-inventory` counted
    the linker's tables of symbols and their names and its list of relocations as part of the
    image, 2.6 MB of them; `boot/efi/mkefi.py` leaves those out of the file, which carries
    relocations in the firmware's shorter form (15 KB). The file is 4.9 MB, not 7.2 or 7.5. The
    script now counts what is in the file. For the image running on Compute Engine
    (`bfd47e1d…e0629dde`, 4,898,304 bytes, 4,813,109 counted): Jaune 31.3%, this package's Lean
    30.3%, Lean's library 28.8%, the OS's Lean 7.6%, C 30,580 bytes or 0.6% from 4,125 lines.
    The bytes of each part below were right; the shares and the total were not.
  - **What is in the builder's image, counted** (2026-11-23; `scripts/image-inventory` reads the
    linker's map). Of 7.2 MB of code and data in image `9cba036e…533321d7`: 2.6 MB is the linker's
    tables for moving the image; 1.5 MB is Jaune, which this project did not write; 1.4 MB is this
    package's Lean, 1.4 MB Lean's own library, 0.19 MB the OS's Lean. C is 29,661 bytes, 0.4% of
    the image, from 4,064 lines: 2,875 of Lean's runtime (the parts printed out and kept) and
    1,189 of this project's (`rt/object.c` 184, `boot/efi/platform.c` 260, `boot/efi/hw.c` 246,
    `rt/apply.c` 134, and six smaller). Not in the count, and in the trusted part all the same: the
    firmware the image runs on, which is not this project's and is far larger than the image; the
    processor's TDX module; inline assembly, which is counted with the C file it is in.
    - Jaune's interpreter and its transaction rules are still in the image (`MessageOp.step`,
      `PlainOp.runCore`, `processTransaction`), though blocks are built with the engine written
      here: what still calls them, and whether it can go, has not been looked at. (Looked at
      and gone, 2026-11-25: below.)
  - **Jaune's interpreter is out of the image that builds for relays** (2026-11-25). What
    still called it was the image answering, beside the builder's own requests, every kind the
    fixtures use: a chain imported by Jaune, a block judged by Jaune, a block built by Jaune.
    `evm-os` and `evm-os-shadow` now answer by the fast engine only (`Evm.serveBuilder`; a
    block being built by another engine is in `Build.Stage` as three functions, so that a
    program which starts none links none), and refuse the rest with status 5. A third image,
    `evm-os-spec` (`EfiSpec.lean`), has every engine, for `run-fixtures --spec` and the
    fixture page. `scripts/build-efi` will not make the first two if the linker's map names
    Jaune's `MessageOp.step`, `PlainOp.runCore`, `HaltOp.run` or `processTransaction`.
    - The image: 4,000,256 bytes where it was 4,898,304 (`c0f6d492…e4f8321a`; the stand-in's
      twin `b385e741…c02c4514`). Counted 3,922,422: this package's Lean 1,383,958 (35.3%),
      Lean's library 1,320,269 (33.7%), Jaune 761,501 (19.4%, from 1,505,013), the OS's Lean
      365,488 (9.3%), C 29,514 (0.8%). What is left of Jaune: decoding of headers, blocks and
      transactions from RLP, the check of a header, the recovery of a signer, the roots of
      transactions and withdrawals, its table of precompiled contracts with the curves and
      hashes under them (the largest part: about 0.25 MB), and the public half of BLS.
    - Run on these images, in TDX on this machine: `lake build` and the hosted tests
      (`evm-test`, `trie-test`, `stateless-test`, `build-test` 850 checks, `bls-test`,
      `tls-test`), which still put every case to both engines; `run-fixtures tdx --limits
      --key` (six requests by the fast engine with the answers Jaune gave, three for Jaune
      refused, the limits, a signed bid); `run-fixtures tdx --spec` (the five chains, by
      Jaune, as before); `check-secret-code tdx`; `run-ask tdx`; 25 slots against the stand-in
      (192 rounds, 190 sent, all valid, the same at the stand-in and signed).
    - `run-ask` had a case that was wrong before this and went unseen: the same bid sent again
      with no relay listening is no longer sent at all, since a block that pays no more than
      one a relay took for the slot is held back. The case now asks for the slot after.
    - **1,000 slots on this image** (the stand-in's twin of it, `b385e741…`; 2026-11-25 00:52
      to 04:13 UTC, blocks 26488731 to 26489730, in TDX on this machine against the stand-in
      relay, the same command as the run before, record in `/data/eth/shadow/gate1000k`).
      Every one of the 1,000 slots had a block sent. 6,941 rounds: 6,790 sent, each judged
      valid by the node, the same at the stand-in as here, and signed; 146 kept back by the
      guest for paying no more than one it had sent; 5 stopped at a witness that fell short.
      No answer from the stand-in other than 200, none missing, no block ready after its slot
      began, the guest never replaced. 6,789 of the 6,790 posts went on the connection kept
      from the post before. Seven rounds a slot at the median, a round 0.75 s (0.35 s the
      guest's own work at the median over all rounds, 0.55 s the host's wait for the last of
      a slot); the last block of a slot ready 0.87 s before it at the median, 0.74 s at the
      10th centile. Blocks held more than in the run before (105 transactions at the median
      against about 90); for requests of a like size the guest took as long as it had (2 to
      3 MB: 0.55 s asked and answered, against 0.57 s).
    - **On Compute Engine from 2026-11-25 04:27 to 12:43 UTC**, with the change after it (the
      firmware's clock stopped while a quote is asked for, above): image `e2010f12…e0e3b4`.
      Before it went: on the images built with both changes, in TDX here, the OS's
      `scripts/test-efi tdx`, `run-fixtures tdx --limits --key --quotes 30`, `run-fixtures
      tdx --spec`, `check-secret-code tdx`, `run-ask tdx`, and 25 slots against the stand-in
      (180 rounds, 178 sent, all valid). There, after the start: the fixtures, the key and a
      bid, and 50 quotes one after another under one key; then the feed, and `docs/live`
      written for the new key (`0x928980a9…`).
    - Not run: the `dev` images in the emulator; `demo/server.py` on `evm-os-spec`; Ethereum's
      suites (the engine did not change); 1,000 slots on the image with the quote change
      itself, which touches nothing a slot's work reaches.
    - Not done: the precompiled contracts and the decoders are still Jaune's.
  - Not done: a bid can still be answered after its slot
    has begun when the parent comes very late (one in 1,432 at the real relays); the builders
    that win go on to the slot's start or past it, and ours stops short of it on purpose (half a
    second in these runs; 0.7 s in the feed on Compute Engine, `builder/feed`);
    transactions with blobs are left out; Ethereum's suites were not run again for these images
    (the engine did not change); what delayed the host's answer to the guest for three seconds,
    once in 6,532, is not known.

What is next, in order:

1. **Building in shadow.** A program on the host follows the chain and each slot puts pending transactions
   and their proofs to the guest; reth's own validator (the code relays run) judges each block built.
   Nothing is signed or sent. The line: 1,000 slots in a row with a valid block, each ready two seconds
   before its slot.
2. **A key that never leaves the guest.** BLS12-381 signing on fixed-width words with no branch on the
   key, held to the existing verification and to known vectors, and its machine code read for jumps that
   depend on the key. The guest signs bids for blocks it has just built and nothing else.
3. **What a win costs.** A day of comparing the bid the guest would have made with the bid that won.
4. **Live.** A top-up signed outside the guest, submission to relays, one block landed, its quote shown.
5. **A faster engine** in place of Jaune, tested against it.

Steps 2 to 4 are done as far as one block (above); step 1's line of 1,000 was not reached and was passed
over by decision. Step 5 is what is next. Its mark, read from the node's own log on this machine
(2026-11-20 to 21, 3,186 blocks as they arrived, not the 121 saved ones, which the log no longer holds):
reth takes 43 ms for a block at the median (28.6M gas, about 640M gas a second), 88 ms at the ninetieth
percentile and 0.6 seconds at the most, outside a trust domain and with its caches warm. The guest takes
3.0 seconds at the median for a block of the same chain, about seventy times as long.

The faster engine (`evm/Fast/`), step by step:

- **How it holds its stack is settled, by trial** (`evm/Fast/Spike.lean`, 2026-11-21). The benchmark's
  loop of eight instructions (PUSH, ADD, DUP, GT, JUMPI) written as one loop whose stack, stack pointer,
  program counter and gas are arguments of their own, in two layouts. On the minimal runtime, 80 million
  instructions: the stack as bytes, 32 to a word, 0.85 seconds (94 million a second); as 32-bit limbs in
  an array, 1.45 seconds (55 million a second). Jaune runs the same loop at 3.1 million a second, and
  both layouts end with the gas and stack Jaune ends with. Bytes it is. The loop's generated C allocates
  only when it halts, its dispatch is a jump table in the object code, and it links against the minimal
  runtime with no function added. What this is not: an engine. Eight instructions, one frame, no memory,
  no state, and an instruction is only a small part of what a block costs. Bounds are still checked
  through `Nat`, which costs a little and can go.
- **Keccak-256 on 25 machine words in variables** (`evm/Fast/Keccak.lean`), the permutation and the sponge
  as one loop reading the input where it lies. Against Jaune's on the minimal runtime: 200,000 hashes of
  32 bytes in 0.11 seconds for 0.42 (3.7 times), 50,000 of 532 bytes in 0.10 for 0.29 (2.9 times). The mark
  set for it was 5 times and it was not reached: Jaune's was less slow than supposed, and at about half a
  microsecond a block this is near what the processor does in C. `evm-test` holds it to Jaune's on 614
  inputs. The witness trie uses it now (`Evm.Trie.hashOf`): `trie-test`, `stateless-test`, `build-test`
  pass, and the 21 saved blocks as a process on the minimal runtime give the same 21 answers in 61.6
  seconds for 65.0 (two runs each), about 5% less. Not rebuilt or run: the TDX image, and the guest.
- **The 256-bit word and its arithmetic** (`evm/Fast/Word.lean`, `evm/Fast/Wide.lean`): four machine
  words; add, subtract, compare, the bitwise and shift operations, BYTE, SIGNEXTEND, CLZ, multiply and EXP
  with no division and no allocation when inlined; DIV, MOD, SDIV, SMOD, ADDMOD and MULMOD by Knuth's long
  division on 32-bit digits (there is no 128-bit multiply or divide to call). `fast-word-test` puts every
  operation through `Nat`'s answer: 29 awkward values and 400 drawn in several shapes, every pair for the
  operations of two (193,050 cases each) and 910,389 triples for the two of three, 5.9 million cases, all
  agreeing, with the same output on Lean's runtime and the minimal one. On the minimal runtime 200,000
  MULMODs take 0.21 seconds for Jaune's 0.89. A first version of the division, written with `for` loops,
  was right and slower than Jaune's, because such a loop builds a tuple at every turn: loops in this
  engine are functions that call themselves. Nothing here is proved.
- **The interpreter** (`evm/Fast/State.lean`, `Machine.lean`, `Interp.lean`): every instruction of Prague
  and Osaka; calls and creations as the loop running itself again on one shared stack; memory as bytes;
  accounts and storage fetched from what stands behind the first time they are touched, changed in place,
  and undone by a journal. `fast-op-test` runs programs through it and through Jaune's interpreter and
  compares how each ends, the gas left and the bytes returned: 166,566 programs of one arithmetic,
  comparison or bitwise instruction on awkward and random operands, and 3,000 programs of 20 to 200
  instructions drawn at random from those that need no world (stack, arithmetic, memory, input, code),
  each returning four words of its stack and a kilobyte of its memory. All agree. On the minimal runtime
  the benchmark's loop runs at 39 million instructions a second for Jaune's 3.1 million; the trial did 94
  million, and why the whole loop is 2.4 times slower than the trial is not found (the profiler needs a
  setting only root can change). Two things found on the way and kept as rules: a function handed to a
  helper from inside the loop was built before every instruction, so calls are made ready and settled
  outside the loop and run by the loop itself; and where two ways of computing a word meet again the word
  is built as an object, so such values are handed on as four numbers. **Not tested at all yet:**
  anything that needs a world or a second call (storage, balances, CALL, CREATE, logs, SELFDESTRUCT,
  precompiles), jumps, running out of gas, and the stack's limits; nothing proves anything; and nothing
  uses it. An empty account that is touched is not removed (EIP-161), which mainnet no longer needs and
  some tests do.
- **121 blocks of mainnet through the new engine, each as its header has it, state root and all**
  (2026-11-21; `evm/Fast/Tx.lean`, `Fast/Block.lean`, `Evm/Bridge.lean`, `fast-replay`). Transactions
  (what one may be and what it pays, access lists, blobs, set-code authorizations, creation, refunds, the
  floor price) and blocks (the two calls a block makes before its transactions, withdrawals, deposits read
  from logs, the two request queues) are written on the engine. `fast-replay` runs a saved block on the
  state its witness gives and compares five things with the block's own header: gas used, the root of
  the receipts (every transaction's success, gas and logs), the bloom of the logs, the hash of the
  requests, and the root of the state afterwards, which is worked out from the engine's world on this
  package's trie after checking that everything the engine fetched was supplied or proven absent. All
  121 saved blocks (26456375 to 26456395 and 26458315 to 26458414, up to 625 transactions and 60M gas)
  agree on all five, on the witnesses as they were saved.
  - The first four agreed the first time they were run. The state root was added after, and 29 blocks
    then failed, not on the root but on the check of what was fetched: the engine had fetched accounts
    for which the witness holds no proof at all. It fetched an account or slot before finding that the
    instruction could not pay for it; a node, finding there is not the gas for a cold read, does not
    read. The answer was the same either way (out of gas), but an engine that reads what it cannot pay
    for asks a witness for more than a node will give. It now prices a read from whether the address or
    slot is warm, which needs no fetch, and fetches only what it can pay for. `fast-replay --where
    ADDRESS REQUEST` is what found it: it names the transaction that first fetches an account and what
    the witness holds for it.
  - Times, on Lean's runtime, at the median of the 121: reading the witness 105 ms, recovering senders
    149 ms, the block 234 ms (48 ms to 3.8 seconds), the state root 132 ms; 651 ms for the four. As
    whole processes on the 21 blocks: 16.6 seconds through the engine for 36.1 through Jaune
    (`evm-serve`), 2.2 times. The process through the engine also does things the service will not need
    it to (the receipts root by Jaune's slow trie) and still does by Jaune things that are slow there
    (decoding, the headers' hashes, the precompiled contracts).
  - What this does not show: anything on the minimal runtime or in the guest; anything about blocks that
    should be refused, or witnesses that are short or wrong (the engine's own refusals are untested);
    Ethereum's test suites. Nothing that serves requests uses the engine yet. The precompiled contracts,
    the decoding of blocks and transactions, the recovery of senders and the receipts root are still
    Jaune's, reached through `Evm/Bridge.lean`. An empty account that is touched is not removed
    (EIP-161); the test suites from Prague on do not notice.
- **The engine answers requests** (2026-11-21; `evm/Evm/Engine.lean`). A stateless request with `JWIF1`
  for its first five bytes is judged by the engine and answered in the same 69 bytes. A refusal now
  carries the engine's world back, so a block the engine refuses is answered invalid when all it had
  read was proven, and "witness short" when not. `stateless-test` puts both judges through the same
  cases and they agree: 279 blocks of the test chains with whole witnesses, 1,143 witnesses with one
  node, key or code left out (564 answered with no verdict by each), a block lying about its state root
  refused, and on three blocks of mainnet 90 of 90 addresses left out answered with no verdict.
  - **On the minimal runtime, 21 blocks of mainnet as processes: 47.3 seconds through the engine for 64.7
    through Jaune, the same 21 answers.** A third less, not the half and more that Lean's own runtime
    shows (23.3 for 36.1), and `engine-time` says why. Of 44.2 seconds through the engine there, running
    the blocks is 30.3, and with every precompiled contract answering at once that it failed (a rough
    floor, not the same blocks) running them is 1.3: about 29 seconds, two thirds of everything, is
    Jaune's precompiled contracts, which are arithmetic on big numbers that the minimal runtime does
    without GMP. One bn254 pairing takes 582 ms there for 162 on Lean's runtime, a 2048-bit modexp 124
    for 4. The 21 blocks call ecrecover 917 times, bn254 addition 226, multiplication 221, pairing 15
    (48 pairs), modexp 37, the KZG check 8. After that: recovering senders 4.7 seconds, reading the
    witness 2.8, the state root 2.5, the receipts root by Jaune's trie 2.2. So what is next is not the
    engine, which is about 60 ms a block there, but bn254 and the other curves on fixed-width words,
    which the plan had last.
  - Not run: the engine in the guest (the image has not been rebuilt since it could not answer `JWIF1`);
    Ethereum's test suites; the 100 further blocks on the minimal runtime. The builder does not use the
    engine.
- **Ethereum's own tests of chains, all of them from Prague on** (2026-11-21; `evm/FastFixtures.lean`,
  `evm/scripts/run-eest`). execution-spec-tests' blockchain tests (v21.0.2, the copy Jaune is held to):
  for each block of each test chain a whole witness is cut from the state as it stands and the block is
  put to the engine as the stateless request the service would be sent, and the fixture is the judge: a
  block it does not mark must be answered valid with its hash and state root, one it marks
  `expectException` must be refused, and the chain must end at the block it names. Jaune imports each
  block too, for the next state and as a second opinion, and agreed with the fixture every time.

  | Suite | Files | Passed |
  |---|---|---|
  | Osaka | 2,333 | 2,333 |
  | Prague | 2,341 | 2,341 |
  | BPO1, BPO2 | 11, 11 | 11, 11 |
  | Cancun to Prague, Prague to Osaka, Osaka to BPO1, BPO1 to BPO2 | 11, 9, 4, 3 | all |

  In all 4,723 files and 34,561 cases: 37,295 blocks accepted and 3,575 blocks refused, every refusal
  a verdict of invalid by the engine (status 3), none a "no verdict". 416 blocks, all in the suite that
  begins in Cancun, are of a fork the engine has no rules for; it now says so (status 4) instead of
  running them by Prague's rules, and those were left to Jaune. The first run of Osaka passed 2,330 of
  2,333 files and found two faults that no block of mainnet had met, both fixed:
  - an account that destroys itself naming itself as the beneficiary, in the transaction it was made
    in, kept its balance until the transaction's end; it is burnt at once, which a later call in the
    same transaction can see (`create_selfdestruct_same_tx`, `selfdestruct_sequences`);
  - RETURNDATACOPY added its offset and length in 64 bits, so an offset near the top with a small length
    wrapped round and read zeros where it should have ended the call (`buffer_src_offset`).
  The pairing check's refusal of a point outside the subgroup, which `bn254-test` could not make, is
  among what passed (`invalid_g2_subgroup`, 79 cases). Not run: the engine- and sync-format fixtures,
  state tests and transaction tests in the same download, which this runner does not read; any fork
  before Prague or after BPO2; any of it on the minimal runtime or in the guest, since it needs JSON.
  The fixture's `expectException` names a reason, and the runner checks only that the block was
  refused, not that it was for that reason.
- **The engine reads the witness as it goes** (2026-11-21; `Witness` in `evm/Evm/Bridge.lean`). An account
  or slot is looked up in the witness's trie when the engine comes to it, by the hash of what it has in
  hand, and the answer is found, proven absent, or not said, which marks the world and ends in "witness
  short". Nothing is made into a state beforehand, and the addresses and slot numbers in a request are
  not used. All 121 blocks agree with their headers as before. In `stateless-test`, of the 1,143
  witnesses with a piece left out the engine now answers 734 rightly and 409 with no verdict, where
  Jaune's path answers 564 with no verdict; neither ever answers otherwise. It is not faster for it on
  Lean's runtime (each lookup walks down from the root, decoding the same upper nodes again: reading the
  witness and running the block took 236 ms at the median before and take 244 now) and a little faster
  on the minimal one, where the 21 blocks through the service take 25.9 seconds for 27.5. Keeping the
  nodes it has opened would be the next thing here.
- **The builder on the engine** (2026-11-21; `evm/Evm/Build.lean`). A request to build that begins `JBLF1`
  is built by the engine: the same template, the same rule for what goes in and in what order, the same
  response, and the same machine of steps that a clock can cut short. A transaction that asks the witness
  for what it cannot prove is undone whole, payment and nonce with the rest, and left out. `build-test`
  puts every case to both builders and both pass all of it, 425 checks each: three test blocks built
  again as given come out with the chain's hash; built by the rule they are blocks Jaune's checker
  accepts; cut short before the first transaction and half way they are still such blocks; and with each
  node, key and code of the witness left out in turn, under both rules, nothing is built or a block the
  checker accepts is (the engine builds nothing 90 times of 808 where Jaune's builds nothing 110 times).
  Three blocks of mainnet built again from their own transactions come out with the chain's hashes by
  both, and by the rule both put in the same number (97, 104, 101). On Lean's runtime the engine takes
  171 to 279 ms for those where Jaune's builder takes 422 to 749, and 32 ms for the test block of 8M gas
  of delegate calls where Jaune's takes 401. A request for a bid (`JBID2`) carries either kind, so the
  guest will sign a block built either way once an image has both. Not run: the guest; blocks of mainnet
  with addresses left out (`build-test real`) by the engine.
  - **Side by side on the chain as it goes** (`builder/shadow --engine both`): each slot's request is put
    to Jaune's builder and then, the same bytes but for its name, to the engine's, with no limit of time
    on either, and the two signed answers must be the same bytes. As processes on the minimal runtime,
    25 slots of mainnet: 25 blocks built, all judged valid by the node's validator, and the engine's
    answer the same as Jaune's in 25 of 25. A slot took Jaune's builder 0.31 seconds at the median and
    1.86 at the most, the engine's 0.26 and 0.38, each time with a process started for it, which is most
    of the smaller figures. Blocks here were small (1.1M gas at the median, 3.9M at the most).
  - **The same in the TDX guest** (image `82c2974d…8f7c0f5e`, built at `774a3d1` with a clean tree;
    `run-fixtures tdx --limits` passes on it): 150 slots of mainnet, 150 blocks built, all judged valid
    by the node's validator, all signed, and the engine's signed answer the same bytes as Jaune's in 150
    of 150. A slot took Jaune's builder 0.28 seconds at the median, 0.55 at the ninetieth percentile and
    3.72 at the most; the engine's 0.25, 0.40 and 1.68. So at the median a slot's time in the guest is
    hardly the building at all, whoever builds: it is the megabyte of request on its way in and what is
    done to it before a transaction runs, which the engine does not change. The engine shortens the slow
    slots: the five slowest for Jaune (3.72, 2.25, 1.78, 1.54, 1.39 seconds) took it 1.68, 0.40, 0.84,
    0.32 and 0.40. And the blocks are small because what is pending in public is small: 1.2M gas at the
    median, 7.3M at the most, under a cap of 8M.
  - **With the cap at 30M, the engine alone** (`--engine fast --gas 30000000`, the same image, the usual
    limit of time): 100 slots, 100 blocks, all judged valid and signed, every one ready at least 3.6
    seconds before its slot (8.8 at the median). The guest took 0.24 seconds at the median, 0.36 at the
    ninetieth percentile and 1.13 at the most, and that slowest was a block of 279 transactions and
    14.6M gas. Gas used was 0.77M at the median and 3.6M at the ninetieth percentile; what the blocks
    were worth to a proposer was 0.0002 ETH at the median and 0.0013 at the most. So the cap no longer
    decides anything: the builder puts in everything pending in public that can go in and is early, and
    what it builds is small because that is all there is in public. A faster engine does not make these
    blocks worth more. Since the test suites passed, `builder/shadow` asks the engine's builder
    unless told otherwise, with no cap but the block's own limit; a run that sends bids (`--live`)
    still asks Jaune's unless told otherwise. (Since then a block of the engine's has been sent and has
    landed: block 26465583, under "Order privacy" above.)
  - After the test suites' two fixes, on the image built from them (`8a1e7d43…3739f134`, at `a973efe`
    with a clean tree; `run-fixtures tdx --limits` passes): 50 more slots in the guest with both
    builders and no cap but the block's limit, 50 blocks valid and signed, the same bytes from both 50
    times of 50; up to 12.4M gas in a block; the slowest slot 2.13 seconds by Jaune and 0.60 by the
    engine. The demo ran this image until the one that connects out took its place (below).
- **bn254 on machine words** (2026-11-21; `evm/Fast/Bn254.lean`): the field in Montgomery form on four
  words, the tower above it, both groups, and the optimal ate pairing, for the three precompiled contracts
  that use the curve. Its constants were worked out from the curve's prime, order and parameter, not
  copied. `bn254-test`: the field against `Nat` on 3,000 pairs, and the three contracts against Jaune's on
  760 additions, 413 multiplications and 42 pairing checks (points at infinity, points not on the curve,
  numbers not under the prime, inputs short and long, gas one short of enough): the same success, gas and
  bytes every time. All 121 blocks still come out as their headers have them. **On the minimal runtime
  the 21 blocks through the service now take 27.5 seconds by the engine for 64.9 by Jaune, 2.4 times, the
  same 21 answers; the median block 1.25 seconds for 2.61.** Running the blocks fell from 30.3 seconds
  to 10.2. What the 26 seconds are now: running the blocks 10.2 (the other precompiled contracts are
  still Jaune's: ecrecover, the KZG check on BLS12-381, modexp), recovering senders 4.7, reading the
  witness 2.8, the state root 2.5, the receipts root by Jaune's trie 2.3. Not tested: a point of the
  twist that is on its curve and not in the pairing's subgroup (making one needs a square root the test
  does not have; the check is there, by multiplying by the order). Nothing is proved, and none of it is
  constant time, which nothing here needs. On the minimal runtime a pairing check of one pair takes 4.5
  ms for Jaune's 574, and a point times a number 0.39 ms.
  - What the precompiled contracts that are still Jaune's cost in those 10.2 seconds, roughly, by
    running the blocks again with one kind failing at once (`engine-time`): the KZG check about 7.4
    seconds for 8 calls, most of a second each; ecrecover 1.3 seconds for 917; the three on bn254, now
    the engine's, 0.9; SHA-256, RIPEMD-160 and identity 0.4; modexp 0.1. With all of them failing the
    21 blocks run in 1.2 seconds. The KZG check is BLS12-381, which is to be done as bn254 was. It
    matters to a checker of blocks; a builder that takes no blob transactions seldom meets it.

What is known to be left in the time: the minimal runtime's allocator (issue #1), the stack held as a
list whose length is counted at every push (3%), extension fields held as lists of big numbers (13%, in
both pairings), keccak in Lean (5%), and a request's 0.9 seconds on its way in.

What it stands on that is not sound yet:

- [ ] **Seven of mathlib's start-up routines are replaced by routines that do nothing** (`evm/rt/start.c`).
      Jaune's modules import mathlib for proofs, which is what this repository's own rule forbids in code
      that runs. Nothing proves that no constant those routines would have built is read; the fixtures
      agreeing is the evidence. The repair is in Jaune: proofs out of the modules that run.
- [ ] **`main` runs on a 64 MiB stack; there is a hole under it now, in images built from 2026-11-25
      20:30 UTC on, and in the one running on Compute Engine since 2026-11-26 15:18 UTC** (`evm/boot/stack.c`, the OS's
      `boot/efi/guard.c`). The lowest 1 MiB of the stack is taken out of firmware's page tables before
      anything runs on it, and a page fault and a double fault are given a stack of their own, so that
      a stack which runs out stops the machine with a line saying so, where before it wrote on into the
      image. 199 lines of C by hand, 1,946 bytes in the image (`4,016,640` bytes, `e5273d96…`; the
      stand-in's twin `d4fc5e9e…`).
      **Run:** `scripts/stack-check dev` and `tdx` (a program on that stack recurses a million deep
      and comes back, then without end: stopped at the top of the hole, said so, halted) and the same
      image on a TDX machine of Compute Engine through `scripts/gce-try`, read by eye, the same three
      lines; on the builder's image in a trust domain here, `run-fixtures tdx --limits --key`,
      `check-secret-code tdx`, `run-ask tdx`, all as before.
      **And 1,000 slots on it here** (the stand-in's twin in a trust domain on this box, blocks
      26494570 to 26495567, 20:25 to 23:45 UTC on 2026-11-25, the command the feed runs with
      `--relay-wait 1500 --slots 1000`, record in `/data/eth/shadow/gate1000o`; the live feed to
      Compute Engine ran beside it throughout). Every slot with a block sent; 11,076 blocks built
      and 10,703 sent, each judged valid by the node here, the same at the stand-in and signed as it
      should be; no answer other than 200; none ready after its slot began. Six rounds, each a
      slot's first, ended with a witness that fell short (status 6) and the rounds after them built.
      A slot's last block was ready 0.82 s before it at the median (least 0.49 s); eleven rounds a
      slot, 0.65 s a round. Nothing on the guest's console after its first line: the hole was not
      reached.
      **On Compute Engine** it is in the builder's image since 2026-11-26 15:18 UTC (`a07875d4…`); before that only the stack's own test had run there. CI runs `stack-check
      dev` since 2026-11-26 (Ubuntu's OVMF on an emulated processor, on GitHub's machine: passed);
      `stack-check tdx` is run by hand.
      **Not done:** how deep a hostile block can make it recurse has still not been measured (what
      that depth can now do is stop the builder, not write on the image); firmware's own stack,
      which the OS's other images run on, is as firmware made it; the tables are written by C by
      hand, where the Nitro target's are decided by a program in the small language.
- [ ] **The three runtime functions it adds are in `evm/rt/`, not in `rt/`**, and are held to Lean's runtime
      only by `evm-test` (212 cases of `powMod`) and by the fixtures. If the service stays, they go through
      what every other runtime function went through.
- [x] **CI builds `evm/` and runs its tests** (2026-11-26, the job `builder` of `ci.yml`, eight
      minutes on GitHub's machine): `evm-test`, `fast-word-test`, `fast-op-test`, `trie-test`,
      `stateless-test`, `build-test`, `bn254-test`, `bls-test`, `tls-test`, then `evm-serve` and
      `evm-serve-min` on every fixture. `image.yml` builds the running image besides. And one
      machine, emulated: `stack-check dev`. Not in CI: Ethereum's own suites (`fast-fixtures`),
      the builder's image in a machine (`run-fixtures`, `check-secret-code`), anything in a trust
      domain, anything that needs a node.

Not done:

- [ ] A witness that is always enough. `evm/witness/fetch` now adds what the service says it lacks and
      tries again, which was enough for 121 blocks of 121; it knows how to add an address or a slot number,
      not a trie node, and a node that keeps no proofs of past state (reth's default) could not supply one.
- [ ] A verdict on a block that is rejected while it runs. That is answered with status 8, which is no
      verdict, because Jaune's error does not carry what had been read up to then.
- [ ] Proofs that the three things the branch of Jaune runs in place of its definitions are equal to them:
      the jump-destination check, sender recovery over fixed-width words, and the bn254 final
      exponentiation. They are tested (above, and `THREAT_MODEL.md`), which was decided to be enough for
      now.
- [ ] Time, beyond the line. A median of 3.0 seconds a block in the guest on one run (above), with the
      slowest block in a hundred at 19.
- [ ] A request on its way in faster than 8.5 MB a second. Each segment is acknowledged on its own and
      costs the guest two exits to the host; acknowledging several at once is the next thing to try.
- [ ] A full check of the attested answer. The quote is checked up to Intel's root key in a browser
      (above); TCB status, revocation and the quoting enclave's version are not, the measurements are compared
      only with ones the same operator recorded, and no one has verified a quote off this host with DCAP.
- [ ] The measurements derived from the image and the firmware, so that a quote can be tied to a commit
      without a TDX machine to boot it on.
- [ ] Any fork but Prague has been run. Cancun and Osaka are accepted and untried.
- [ ] More than one request at a time, or anything else while one runs: the machine reads no packet until
      the import returns.

## The OS

Lean all the way down, booting in a Nitro Enclave with no Linux, no libc and no AWS-supplied boot files,
answering its parent over vsock and returning an attestation that verifies off-host.

**Done on 2026-11-15.** `silo-os.eif`, as CI built it, ran in a real Nitro Enclave (m5.xlarge, us-east-2,
not in debug mode). From its parent it answered the whole test conversation; its self-test digest was the
one computed on Lean's own runtime; and the attestation document it returned verified on another machine,
against the AWS root, with the nonce that was sent and the measurements CI reproduced from source. The two
documents are kept in `verify/vectors/`, and `boot/README.md` records what a real enclave looked like to
the image.

### Done

- [x] The demo service: framing and commands as pure Lean, with tests (`Demo/`, `demo-test`).
- [x] Measured what compiled Lean needs from a runtime: 108 functions for everything here and for
      the first service built on it (`scripts/measure-runtime`, `rt/live-symbols/`).
- [x] The minimal runtime (`rt/`): same output as Lean's own runtime for the self-test, the big-number test
      and the demo service, as a process on Linux and macOS, and under AddressSanitizer and UBSan. In a real
      enclave the self-test digest matched.
- [x] The boot stub (`boot/`), entered three ways. A real enclave uses the Linux boot protocol's 64-bit
      entry with the image at 1 MiB, which then moves itself to where it runs. The 32-bit entry and the PVH
      entry have only been used by QEMU. No loader has put the image anywhere but 1 MiB, so a test shape
      does: it moves itself to 48 MiB before entering, and the image finds its way home and runs the
      self-test; moved on top of where it has to go, it says so and stops.
- [x] The kernel image (`<name>.bzImage`, made by `mkimage`) and the enclave image file packed from it with
      AWS's open-source builder (`scripts/build-eif`). CI builds both twice from nothing and they agree byte
      for byte; a real enclave reported the same measurements.
- [x] Lean on bare metal: the self-test and the big-number test print over serial what they print as
      processes. Under QEMU only (a real enclave ran the self-test, not the big-number test).
- [x] The device layer in Lean: checked access to registers and device memory, virtio over memory-mapped
      registers, polled queues.
- [x] The vsock protocol in Lean, with scenarios and a fuzzer, and the socket device driver. In a real
      enclave, and under QEMU against Linux's vhost-vsock and against vhost-device-vsock.
- [x] The boot heartbeat (connect to the parent, send `0xb7`, expect it back), when the command line asks
      for it with `silo.heartbeat=CID:PORT`. `nitro-cli` accepted it from a real enclave.
- [x] The Nitro Secure Module: its messages (`Kernel/Nsm.lean`) and its driver
      (`Kernel/SecureModule.lean`). `attest` and `random` are served from the device, and random bytes
      come from it and not from the processor's generator. In a real enclave, and against the module QEMU
      emulates.
- [x] The demo service as a whole machine (`silo-os`), answering the test conversation (`sim-test`) and the
      parent's client (`ask`) from a real enclave's parent, through socat.
- [x] The off-host attestation verifier (`verify/verify-attestation`, Python: COSE signature, certificate
      chain to the AWS root, the document's shape, measurements, nonce). Tested against documents forged
      under a made-up authority and against two a real enclave returned, one of them from debug mode, which
      it refuses. It holds the chain to revocation lists it is given (`--crl`), tested on made-up lists and on
      the one AWS publishes for the first authority under its root.
- [x] The probe (`virtio-probe`): what a machine looks like from inside. Its report from a real enclave is in
      `boot/README.md`.
- [x] Memory with only the rights it needs: code not writable, data not runnable, nothing else mapped, a hole
      under the stack, exceptions on their own stack (`scripts/check-protection`). The image and device
      registers are mapped in 4 KiB pages and the registers uncached; the heap in 2 MiB pages. The checks
      themselves are run under QEMU only: they stop the machine on purpose. An image mapped this way has
      run in a real enclave (`boot/README.md`).
- [x] A rehearsal under QEMU's emulation of a Nitro Enclave, in every CI run: QEMU unpacks the EIF and boots
      it, the heartbeat goes to the parent at address 3, the service answers its test conversation, and the
      attestation document carries the measurements AWS's builder wrote down.
- [x] The socket driver and the Secure Module's against a device that lies (`driver-test`,
      `rt/hosted/machine.c`): on a machine made of ordinary memory, with the real device layer, the test
      writes what it likes into the queues and the drivers are never led outside what they were given. A device that takes nothing the driver sends leaves
      the socket stuck, and the machine stops.
- [x] The memory mapping's checks and the big-number test in a real enclave, on 2026-11-16 (an m6i.xlarge,
      debug mode, `scripts/enclave-checks`): each of the ten forbidden things was refused there as under
      QEMU, the page beside the device registers included, and the big-number test printed the 71 lines
      Lean's own runtime prints. The images are the probe, which answers the boot heartbeat first; an
      image that does not is shown nothing of.
- [x] Timing that does not depend on data: the boot stub turns the processor's mode on where it is offered.
      In a real enclave on an m6i.xlarge (Xeon Platinum 8375C) on 2026-11-16 it was offered and turned on;
      under QEMU, and on the m5 used before, it is not offered.
- [x] Proved about the vsock protocol (`Kernel/VsockProofs.lean`): no packet and no sequence of packets and
      calls makes the table of connections hold more than the endpoint allows, and a write takes no more
      than the peer has said it has room for. Not proved: that the packets a write emits carry exactly the
      bytes it says it took, and the counters once they wrap; the scenarios and the fuzzer cover those.
- [x] AWS's image builder is built in CI from source at a fixed commit, with every dependency's version fixed
      by a lock file kept here (`third_party/eif_build/`) and a fixed compiler.
- [x] Lean images build on any host, given an unpacked x86-64 Linux Lean release (`scripts/build-bare`). The
      measurements that count are those of the image built on x86-64 Linux, as CI does.

### Proofs about the runtime's Lean

`Runtime/BigProofs.lean`, checked by the build, on Lean's three standard axioms. `Runtime/Utf8Proofs.lean`,
checked by the build too, but its questions about bytes are settled by `bv_decide`: a SAT solver's answer
checked by compiled code, so those theorems also trust the compiler that ran the check.

- [x] What number a row of limbs is, and that `trim` leaves it as it was.
- [x] `add` returns the limbs of the sum; `sub` of the difference where there is one; subtraction of
      natural numbers stops at zero.
- [x] `mul` returns the limbs of the product.
- [x] `compare` says which of two numbers is larger.
- [x] One more decimal digit is times ten plus the digit.
- [x] Signed multiplication.
- [x] Signed addition and comparison, on numbers with no zero limb on top. Comparison also assumes that a
      number passed as below zero is not zero: `intCompare` would call "minus zero" less than zero.
      `Mini/Number.lean` is shown never to pass one for an integer that arrives as a tagged word (the sign
      it passes is 1 only for a number below zero), nor for one that arrives as an object of the kind this
      program makes, whose top limb is not zero. That `checked` stops on any other object is not proved.
- [x] Shifts left and right by any count a machine word holds (times and divided by that power of two,
      rounding down), `and`, `or`, and powers for any exponent a machine word holds.
- [x] Division: the quotient rounded down and the remainder, for any dividend and any divisor that is not
      zero and has no zero limb on top. By a single limb, and by two limbs or more, which is Knuth's
      algorithm D. Proved of that one: the shift sets the divisor's top bit; each guess at a quotient limb
      is never too small and at most one too large, and `refine` gets there in at most twice round, so its
      count of four is never used up; taking the guess off says rightly whether it went below zero; and
      putting the divisor back once then leaves the right remainder, the carry out of the top cancelling
      the borrow. On top of it `natDiv` (by zero gives zero), `natMod`, `intEdiv` and `intEmod` are what
      Lean's `Nat` and `Int` define. A quotient or remainder can come back with zero limbs on top, and a
      zero quotient with a minus sign; `Mini/Number.lean` takes the limbs off and makes any zero plain
      zero, which is proved (the item after the next).
- [x] `Runtime/Utf8.lean` against the standard's table (RFC 3629), stated in plain arithmetic
      (`Runtime/Utf8Proofs.lean`). `write` gives the table's bytes for every character up to U+10FFFF.
      `strict` says one, two, three or four exactly when that many bytes are there and they are the encoding
      of a character Unicode allows, so never for a surrogate, an overlong form or anything above U+10FFFF.
      Where `strict` finds a character, `read` returns the one those bytes encode and `claims` steps over
      exactly its bytes. Not stated: what `read` and `claims` answer on bytes that are not well formed, where
      they follow Lean's own runtime, which is C and has no definition here to be held against.
- [ ] That `Mini/Number.lean` hands the arithmetic the right limbs and reads its answer rightly. Proved at
      both ends of a call to the arithmetic, for numbers of every size, and for nine operations on natural
      numbers as wholes (`Mini/NumberProofs.lean`, on Lean's three standard axioms), about the program as
      its language defines it. Not proved: what the wholes assume, and the other operations as wholes (the
      last paragraphs here).

      A number that fits in a tagged word:
      - Going in, a natural number: `limbs_of_word`, and `nat_limbs` for one that arrives as a tagged
        word, leave in memory an array holding the limbs of that number, with no zero limb on top. They do
        nothing C leaves open and change nothing outside the room the allocator gave. All that is assumed
        of the allocator is that it returns an address.
      - Going in, an integer from -2^31 to 2^31 - 1, which arrives as a tagged word holding its 32 bits:
        `int_sign` gives 1 if it is below zero and 0 if not, and `int_limbs` leaves an array holding the
        limbs of the integer without its sign, -2^31 included, on the same terms as above.
      - `trimmed`, for any array of limbs: its loop reads only those limbs, changes nothing, and gives the
        count without the zero limbs on top.
      - Coming out, a natural number: `nat_result` and `nat_from`, where the number in the array is below
        2^63, give back the tagged word for it (twice the number, and one), whatever zero limbs the
        arithmetic left on top.
      - Coming out, an integer: `int_result`, and `int_from` on an array as the arithmetic returns one
        (limbs, then a sign), where the integer is from -2^31 to 2^31 - 1, give back the tagged word
        holding its 32 bits, whatever zero limbs were left on top. A zero with a minus sign comes back as
        plain zero. The integer `int_from` is proved to read is `signedValue`, the one
        `Runtime/BigProofs.lean` proves the arithmetic's answers about.

      A number that is an object (a header, a sign, a count and that many limbs of four bytes):
      - Going in: `checked` passes an object whose top limb is not zero and whose sign is 0 or 1, gives its
        count and changes nothing. `limbs_of_object` leaves an array holding the object's limbs. On those,
        `nat_limbs` does so for a natural number of 2^63 or more, `int_limbs` for an integer outside
        -2^31 to 2^31 - 1, and `int_sign` gives the sign the object holds.
      - Coming out: `big_new` leaves an object holding a sign and the first limbs of an array. On it,
        `nat_result` and `nat_from` for a number of 2^63 or more, and `int_result` and `int_from` for an
        integer outside -2^31 to 2^31 - 1, give back an object holding the array's limbs without the zero
        ones on top, so the same number, with a top limb that is not zero. What goes out is therefore what
        the theorems about going in assume of what comes in.
      - What these assume of the allocator, as hypotheses in each statement: the room it hands out shares
        no byte with the object or array being read, and handing it out left that object or array as it
        was. Nothing is assumed of what the room held. Also assumed: that an object's address has its
        lowest bit clear, which is how the program tells it from a tagged word, and that an array has
        fewer than 2^32 limbs. Where an array is given up at the end (`nat_from`,
        `int_from`), the object is shown right in the state `lean_dec` is handed, and is what the function
        gives back if `lean_dec` returns; what `lean_dec` then does to memory is the allocator's and is
        not stated here.
      - Not proved of `checked`: that it stops on an object that is not well formed. The theorems say what
        happens for an object that is.

      An operation as a whole, from the words compiled Lean hands in to the word it gets back:
      - `lean_nat_big_add`, `_sub`, `_mul`, `_div`, `_land` and `_lor`. Handed two natural numbers as
        compiled Lean holds them (a tagged word below 2^63, an object of its own from there up), if the
        operation returns, it returns the sum (the difference stopping at zero, the product, the quotient
        with division by zero giving zero, the and, the or) as compiled Lean holds it, and every object
        that was there before is there and as it was.
      - `lean_nat_big_eq`, `_le` and `_lt`, on the same terms, return 1 where the numbers are equal (the
        first at most the second, the first below the second) and otherwise 0.
      - They hold for any amount of fuel: a run that finished finishes the same with more.
      - They are statements of an operation that returns. Where `lean_alloc_object` does not return, each
        function on the way is shown not to return either, so none carries on with an address it was not
        given.
      - What they assume, each a hypothesis in the statement. Of the allocator (`Allocator`): room it
        hands out is at an even address, was no object's, and is the new object's; handing it out, and
        giving up an array of limbs, leave every other object there and as it was; and writing inside
        objects that were handed out does not disturb it. Of the compiled arithmetic (`Computes`,
        `Compares`): handed two different arrays of limbs, each an object of its own, it returns an array,
        an object of its own, holding what the function in `Runtime/Big.lean` gives for those limbs (for a
        comparison, that function's answer), and leaves every object but the two there and as it was. And
        that the arithmetic's answer has fewer than 2^32 limbs.

      Not proved:
      - The assumptions. Nothing shows that `Mini/Alloc.lean`, with the reference counting above it,
        meets `Allocator`; no allocator is shown to. `Computes` and `Compares` are what the Lean compiler
        and Lean's own array code are trusted for.
      - The other operations as wholes: `lean_nat_big_mod`, the shifts, the power and the logarithm, the
        conversions to and from machine words, `lean_cstr_to_nat`, and every operation on integers.
      - An answer of 2^32 limbs or more, where `big_new` reports that memory has run out.

### The code under Lean, written in Lean

`Mini/` is a language of 64-bit words, small enough to define exactly (`Mini/Run.lean`), from which C is
printed. What is reasoned about and what is compiled are then the same text.

- [x] The language, its meaning as an interpreter that fails wherever C leaves the outcome open, and its
      printer.
- [x] The allocator in it. Its C is printed when the runtime is built, and the runtime's tests pass on it as a process, under
      the sanitizers and on bare metal. Run as the language defines it, it never reads memory nothing has
      written or steps outside an array, over a test of 300 requests and frees.
- [x] First proofs about the allocator, for every input (`Mini/AllocProofs.lean`): what `class_bytes` gives
      for a small class, and that a request of 1 to 4096 bytes is given a class whose block holds it with
      fewer than sixteen bytes to spare.
- [x] `rt_malloc` itself, on one path, for every state and size that meet its conditions (`malloc_fresh`): a
      request of 1 to 4096 bytes, with no freed block of its class waiting and room on the heap, does
      nothing C leaves open, returns the front of the heap past a sixteen-byte header holding its class
      and "in use", and changes nothing else.
- [x] Memory (`Mini/Memory.lean`): reading back a word just written gives the word, and a write leaves
      every read of other bytes as it was.
- [x] `rt_malloc`'s other path for a small request (`malloc_reuse`): with a freed block of its class waiting,
      whose first word is its link and whose header says it is free, it hands out that block, takes it off
      its list, clears the link, marks it in use, and changes nothing else.
- [x] `rt_free` for a block of a small class that is in use (`free_small`), for every such state: it marks
      the block free, writes zero over every byte it held (the loop, for any size: `zero_loop`), links it in
      front of its class's list, and changes nothing else.
- [x] The first of the invariant (`Mini/AllocHeap.lean`): a heap is in order when the blocks handed out so far
      lie one after another from where it began, each behind a header that says its class and state. A small
      request served from fresh heap keeps it in order with the new block added (`malloc_fresh_in_order`):
      so such a block shares no byte with any handed out before, and every earlier header is untouched.
- [x] The heap stays in order through freeing and reuse too. Writing inside a block's own bytes, marking a
      block in use or free, and zeroing it leave every header as it was (`Laid.frame_body`, `Laid.mark`,
      `Laid.zeros`); so freeing a block that was handed out (`free_small_in_order`, about the program
      itself) and handing one out again (`reuse_keeps`) keep the same blocks laid as they were.
- [x] The allocator on small blocks, for any sequence of calls (`Mini/AllocHeap.lean`). A heap is sound when
      the blocks handed out so far lie one after another, each behind a header that says its class and
      state, and every class's list is a chain of freed blocks of that class, none on it twice. Proved:
      - no two blocks that were handed out share a byte, headers included (`Laid.separate`);
      - whatever is written inside a block's own bytes, every header stays as it was (`Laid.frame_body`);
      - a heap from which nothing has been handed out is sound (`empty_sound`);
      - `rt_malloc` for 1 to 4096 bytes, from a waiting freed block or from fresh heap, and `rt_free` of a
        block that was handed out and is in use, each do nothing C leaves open and leave a sound heap sound
        (`malloc_reuse_sound`, `malloc_fresh_sound`, `free_small_sound`). These are about the program
        itself, and one call's result meets the next call's conditions.
- [ ] Still outside those theorems: blocks over 4096 bytes (the loop that finds a power of two, and their
      lists), the first call (which asks the platform for the heap), and running out of room, which stops
      the machine through a call out of the program. That a freed block is all zero is shown for the
      moment it is freed (`free_small`); it is not yet part of what "sound" says, so it is not shown to
      still hold later.
- [ ] What the caller has to keep to, and nothing here checks: that it frees only what it was handed, once.
      Freeing a block twice is caught by the header and stops the machine; freeing an address that was
      never a block is not.
- [ ] That the printer and the C compiler keep the meaning. Trusted, and now tested for the allocator:
      `scripts/fuzz-alloc` puts made-up requests (every size, frees, words written and read back, a block
      freed twice, running out) to the program as its language defines it and to the printed C compiled
      under the sanitizers, and they have to agree on every answer. Three faults put into the C on purpose
      were each caught within a few rounds. CI runs a short one. The other programs have nothing like it
      yet: freeing, numbers and arrays need objects made up for them, which is the next harness.
- [x] Giving up references and freeing (`Mini/Free.lean`): the same checks as the allocator's
      printed C. Not yet run as the language defines it, and nothing proved.
- [x] What a number too large for a word is in memory (`Mini/Number.lean`), in place of `rt/big.c`.
- [x] Arrays and byte arrays (`Mini/Array.lean`), in place of `rt/array.c`.
- [x] The small cases of shifts, powers and logarithms (`Mini/Small.lean`) and Lean's byte hash
      (`Mini/Hash.lean`), in place of `rt/nat.c` and `rt/hash.c`. The hash, run as the language defines it,
      gives what Lean's own gives.
- [x] Strings (`Mini/String.lean`), in place of `rt/string.c`. Run as the language defines it against Lean's
      own strings (`mini-test`): every operation, every byte position on and off a character, shared and
      unshared, with and without room. Any read of a byte not written, write past an object or into a
      freed one, or overlapping copy fails the run; faults put in on purpose (an off-by-one in the room
      check, a missing clamp, an over-read, a copy one byte long) were each caught. Not yet proved.
- [ ] Strings proved in bounds: every read and write inside the objects it was given or made.
- [ ] The rest of `rt/`, a file at a time: making objects permanent, start-up, stopping.
- [ ] Say where each piece of hand-written C and assembly comes from in other systems, and where it parts
      from them: the boot header and page tables (Linux's boot protocol and `head_64.S`, seL4's boot code),
      polling instead of interrupts (Solo5, DPDK), size classes (Linux's SLUB, seL4 has no kernel heap at
      all), closures (`caml_applyN` in OCaml), one address space at full privilege (MirageOS, Unikraft).
      References by file and function, never copied code.
- [x] The real mapping (`Mini/Map.lean`), in place of the page-table code in `boot/early.c`, which keeps
      only the reload of the root. `mini-test` asks it about every 2 MiB stretch of the first four
      gigabytes and every 4 KiB page of those mapped small: none is both writable and runnable, each maps to
      itself, and the code, constants, data, the stack's hole, heap and registers each get what they should.
      Faults put in on purpose (data runnable, the hole mapped, registers cached) were each caught. The whole
      `boot_map` is run only under QEMU (`scripts/check-protection`): the interpreter keeps memory as a
      chain of single-byte writes, and 3,500 words of page tables make that take minutes.
- [ ] Prove the mapping: every entry `boot_map` writes is inside the directories or the tables it was
      given, and no entry is both writable and runnable.
- [ ] Memory in the interpreter that does not slow down with every write, without changing what it means.
- [ ] A back end for the small language that writes x86-64 machine code itself, no C compiler, starting with
      the boot path (a stage0 / Forth-style bootstrap: a tiny, checkable translator instead of clang for the
      code that runs before memory protection is on). Then the translator, being small, can be checked
      against the interpreter instruction by instruction, and in time proved.
      Calling a function through its address, and floating-point bits, need the language to grow first.

### What the program's text does not say: speculation and bits that flip

The proofs are about what the program computes. They say nothing about what a processor does ahead of
knowing, or about memory that changes without being written. The parent shares the machine's cache with
the enclave, chooses every byte it parses, and may own the memory rows beside its own. One program running
one thing at a time removes the attacks that need the attacker's code inside, or something to interrupt;
it does not remove these. Four things to do about them:

- [ ] Build what we compile with the compiler's hardening against speculation: speculative-load hardening
      (a bounds check guessed wrong cannot feed a read out of bounds), retpolines, and hardening of
      straight-line speculation. The compiler Lean ships takes all of them for this target. That covers the
      C here, the C printed from `Mini/`, and the Lean modules compiled for an image. Measure what it costs
      in time and size. Lean's own `Init` and `Std` come compiled without it, about half an image; hardening
      them means building Lean's library ourselves, which is a step of its own.
- [ ] Catch corruption where it cannot be prevented. The allocator's headers hold values that are checked on
      every free and reuse. Offer the same to services: a cell that keeps a value in two forms and stops the
      machine if they disagree when it is read, for a key, a counter or a limit.
- [x] Tricks from C libraries, in the small language and proved or checked: an index past a bounds check
      masked without a branch (Linux's `array_index_nospec`, `Stmt.inBounds`, in strings and in `hw.c`);
      a compare and a select whose time no secret decides (libsodium, BearSSL: `Mini/Secret.lean`, used
      from Lean as `Secret.equal` and `Secret.select`), with a check of any function's text for the same
      (`Mini/Constant.lean`); the allocator's wipe kept from the compiler (OpenBSD's `explicit_bzero`,
      `Stmt.keep`); eight ASCII bytes at a time (glibc, musl, simdjson), reading only what belongs to the
      string; and sums and products of sizes checked in the language instead of assumed of Lean's header
      (`Mini/Checked.lean`). The arithmetic in each is proved in `Mini/WordProofs.lean`.
- [ ] Keep secrets out of reach of a guess: not beside input that is being parsed, and wiped the moment they
      are finished with. Say how in `CONTRIBUTING.md`, and make the runtime help where it can.
- [ ] Say all of this in `THREAT_MODEL.md`, which today says only that speculation is left to AWS: what the
      design removes, what the build hardens, what is caught, and what stays AWS's (the memory itself, and
      what one guest can do to another's).

### Hardening the OS, before anything secret runs on it

Nothing is open here.

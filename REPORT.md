# A block builder in Intel TDX, with far less inside it

This is a report on [`evm/`](evm/README.md) for people who build Ethereum blocks in trusted execution
environments (TEEs). It was written on 2026-11-24, revised on the 25th, 26th, 27th and 28th and on
2026-12-01, and reworded on 2026-12-03. A [shorter version](https://posix4e.github.io/cluck/report.html)
is on the project's site.

The runs behind the numbers are recorded in [TODO.md](TODO.md), most with their commands. Some figures
were counted from the runs' own records for this report and appear nowhere else. Those records are
files on the machine that made them and are not published. The programs that count them are published
(`evm/builder/tools/`), and so is every key a bid was signed with (under "Check it yourself").

Weak points are covered briefly here. [THREAT_MODEL.md](THREAT_MODEL.md) is the model in one page: the
OS first, and the builder as its example. It is about the source, and this report is about the image that
runs; where they differ on anything else, the threat model is right. The builder's weak points were first
written down at length, as they were found, in the [long threat model][long] that page replaced. It is
kept as it last stood, and this report cites it where it has the detail.

## The claim

A builder that runs in a TEE asks the people who send it transactions to trust whatever is inside the
TEE. Where builders have said what that is, it is a Linux image: a kernel, an init system, a C library,
a TLS library, an execution client, the builder, and whatever configures them at boot. BuilderNet's
nodes, for example, were described in [its release notes of April 2025][bn] as full Linux TDX images
holding rbuilder, Reth, a proxy for order flow and one for attestation.

That is what BuilderNet described then, not what it runs now. [Its documentation][bn-now], read on
2026-11-28, says that BuilderNet "is currently transitioning to a new security model" and that during
this period its nodes "are not running in TEEs", while its backrunning and routing services still do.
(The documentation changed on 2026-09-29. It gives no reason and no date for a return.) So this report
compares against a design that was published, not one that is running. In such an image the kernel, and
anything that runs with the kernel's privileges, can read the transactions.

Our builder's guest is one EFI program of 3.2 MB. There is nothing else above the firmware: no kernel,
no C library, no OpenSSL, no shell, no file system, and one listening TCP port. The network card
driver, Ethernet, IP, TCP, DNS, TLS 1.3, X.509, HTTP, the EVM, the Merkle-Patricia trie, BLS signing,
SSZ and the builder itself are all Lean, in that one program.

Lean is a memory-safe language. There is no pointer arithmetic, and an array index is either checked
when it is used or proved in range at compile time. That holds as long as the compiler and the C under
the program are correct. It is all "Lean" means here. It does not mean proved, and no proof covers the
builder. The 0.9% of the image that is C parses no frame, no request and no certificate. (Compiled Lean
also has small functions from Lean's own C header inlined into it, which count references and reach
into objects. We count them as Lean, although by instruction count they are most of the compiled code.
The figure is under "What is inside".)

The claim is narrow. It is about what is inside the TDX VM and can therefore read a transaction there:
one program of this size, not a Linux image. We do not claim that someone who sends this builder a
sealed transaction has less to trust overall. The machine that feeds the guest is outside the TEE and
nobody measures it. It chooses every other transaction in every block, so it can put its own
transactions before and after a sealed one as often as it likes. Nobody has tested what it can learn
about a sealed transaction that way. Until someone other than the feeder has, read this as "less
inside", not "less to trust".

The builder runs today in a TDX VM on Google Cloud. While it has a block to build on, it builds a block
about three times a second from the public mempool (about twenty blocks a slot). It signs its bids with
a key generated inside the VM and posts them itself to Flashbots, Ultrasound, Aestus and Titan. Anyone
can follow one of those bids from a relay's public list back to the source it was built from. (Three of
the four relays returned such a list when we asked.) How to do that is below, along with where the
chain is weaker than it looks. (The builder did not bid from 06:40 to 15:03 UTC on 2026-11-26. The
feeder had stopped itself because of refusals that are described in the record at the end.)

Four things it is not:

- **It is not a competitive builder.** It sees only the public mempool. At the median its blocks were
  worth 18% to 45% of the winning ones, and as little as 4.5% when summed (twelve measurements,
  below). Proposers have taken two of its blocks with nothing paid for them, out of some
  65,400 slots it bid in, and neither was the best bid for its slot (under "What it does").
- **It protects nothing private yet.** The running instance holds a key for signing bids, which
  protects no money. Anybody has been able to send it a sealed transaction since 2026-11-25, through a
  door described below, but nobody outside the project has.
- **It is not the same design as a builder with its node inside.** Here the node is outside the TDX VM
  and gives the guest transactions with proofs of the state they touch. That is what lets the inside be
  small. It also means that the machine that feeds it, which nobody measures, sees the public flow and
  chooses what the builder sees of it. Private flow has to be sealed to the guest. That is shown here
  only for single transactions that this project sent to itself. Sealing hides a transaction's bytes
  from the feeder but not what the transaction does, which is the limit on the claim stated above. The
  relays are sent every block whole, as any builder's relays are. So 3.2 MB is the size of a builder
  that does not yet do a winning builder's work.
- **It is neither old nor reviewed.** The repository's first commit is from 2026-11-16. The network
  stack, TLS and signing in it were written in the days since, and nobody outside the project has read
  any of it.

Terms used below:

- The *guest* is the program in the TDX VM.
- The *host* is the machine the guest runs on and whoever operates it. On Google Cloud that is Google.
- The *feeder* is another machine, ours, running an ordinary node. It sends the guest transactions and
  proofs over the internet.
- The *feed* is the feeder's program as it runs all day against the guest on Google Cloud.
- A *round* is one request from the feeder and the block the guest builds and sends for it. A slot has
  several rounds.
- A *head* is the chain's newest block. Its first round is the first round for the slot after it.
- A *witness* is the set of proofs a request carries.
- A transaction is *sealed* when it is encrypted to a key the guest generated (HPKE as in RFC 9180, to
  an X25519 key), so that the feeder carries it without being able to read it.
- The *door* is a program of ours on a second ordinary machine. Through it anybody can ask the guest
  for its keys with a quote, or hand it a sealed transaction, and nothing else.
- The *test relay* is a small program of ours that accepts whatever it is sent, as a relay would, and
  records it.

## What is inside

This is the image as it runs on Google Cloud, counted from the linker's map and the file
(`scripts/image-inventory`):

| Part | Bytes | Share | Who wrote it |
|---|---:|---:|---|
| The builder: engine, trie, TLS, bids, relays | 1,544,320 | 48.9% | this project, in Lean |
| What remains of Jaune, an executable specification of the EVM in Lean | 757,633 | 24.0% | a third party ([skbaek/jaune][jaune]), in a fork with changes made here |
| Lean's standard library | 411,009 | 13.0% | the Lean project |
| The OS: network card drivers, Ethernet up to TCP, DNS | 365,488 | 11.6% | this project, in Lean |
| Start-up code and constants of compiled modules, relocations, and 1,093 bytes of two libraries (batteries, mathlib) | 49,364 | 1.6% | the compiler, the linker, those libraries |
| C | 29,389 | 0.9% | 2,790 lines generated at build time from programs kept as data in Lean (`Mini/`), 1,483 written by hand |
| Counted | 3,157,203 | | shares are of this; the file is 3,197,440 bytes, and the rest is headers, the linker's own tables and padding |

About 16,000 lines of the Lean in it were written here (67 modules, 15,808 lines with their comments):
the OS's network stack and drivers, the builder, the execution engine, TLS and its cryptography.

This image has run since 16:44 UTC on 2026-12-07. The one before it ran from 23:53 UTC on 2026-11-26,
and this report calls it the image of 26 November. That one was 4.2 MB (4,160,512 bytes). The megabyte
between them was Lean's standard library: the part of it that only the compiler uses was linked in and
set up at every start, and never read. It is now left out (`scripts/runtime-start`). The new image also
has the two rules for sealed transactions given under "What a relying party trusts", and its guest
drives the network card from one loop shared with the OS. **Every measurement in this report is of the
image of 26 November or an earlier one, except where it names the image of 7 December.**

The C is the allocator and reference counting that compiled Lean relies on, the entry from firmware,
the primitives the drivers call to reach a device's registers and memory, the TDX calls for a report
and a quote, and the guard under the stack (below). It moves bytes and addresses that come from
firmware and from devices. It interprets none that come over the network.

Lean's own runtime, which is C++ with a big-number library, is not in the image. We wrote a replacement
for what compiled Lean relies on. Big-number arithmetic and UTF-8 handling are in Lean (`Runtime/`).
The allocator, reference counting, arrays and strings are programs in a small language that are printed
as C (`Mini/`). The rest is written by hand. "Lean's standard library" in the table is the library that
ships with Lean, which comes compiled.

What that count leaves out, or makes look better than it is:

- **Firmware is not in it**, and firmware stays underneath the whole time. The firmware we build from
  source on our own machine is a 4 MB file of compressed C, as large as the image. Google's can't be
  inspected. See the next section.
- **We did not measure a Linux image for comparison.** We looked up one published size. The image of
  [BuilderNet v1.6][bn16] (December 2025, the last release with public notes) for TDX on Azure is a
  disk image of 326,107,648 bytes. Its notes say it holds rbuilder, Reth, Lighthouse, FlowProxy,
  HAProxy, a proxy for attestation, an operator API and acme.sh on a Yocto Linux. That is 102 times the
  3.2 MB here, but the two are not the same kind of thing. We did not download the file or look inside
  it. A disk image has room in it that is not code. Theirs holds two clients that follow the chain
  inside the TEE, where this builder is shown proofs against a header it is given (see what the feeder
  can still do, below). And a Linux guest all but leaves the firmware behind once its kernel has
  started, where this program never does (next section). "Far less" is a claim about how much has to be
  correct for a transaction to stay unread: a kernel and everything that runs with its privileges,
  against one program. A ratio of two file sizes does not measure that.
- **Jaune is someone else's code, a quarter of the image, and still does part of the work.** We wrote the
  interpreter that runs transactions, and tests hold it to Jaune. Jaune's own interpreter was removed
  from the image on 2026-11-25. (The image was 4.9 MB with it, and a request could ask for a block
  built by it. Such a request is now refused.) Jaune still does these: decoding blocks, headers and
  transactions, recovering senders, checking the header, the precompiled contracts with their curves
  and hashes, and the withdrawals trie. (The receipts trie was Jaune's until the image of 23:53 UTC on
  2026-11-26. The transactions trie still is, for a request that does not say its block may continue
  from the one before. The feed's requests say so in every round but the first after the guest has
  dropped what it kept.) The fork we use differs from upstream. In three places it has code that
  nothing proves equal to the specification, and in one the compiled code differs from the definition
  on purpose. Nobody here has reviewed Jaune itself.
- **The compilers are trusted**: Lean's, and the C compiler and linker behind it.
- **"C" here means compiled from a C source file.** Compiled Lean is C that the Lean compiler
  generated, built against Lean's own header. The small functions from that header that end up inlined
  in it (counting references, reading a field) are counted as Lean. **They are most of it.** Of the
  2,671,210 bytes of code compiled here from Lean (this project's and Jaune's, 95 modules), 1,900,944,
  or 71%, are instructions whose source line is in that header. Another 307,445 (12%) have a line in
  the C the compiler generated for the module, and 462,821 (17%) have no line. Half of the header's
  share is reference counting. So the rows above for this project's Lean and for Jaune say whose
  program the bytes implement, not who wrote the instructions. Seven in ten of the instructions come
  from 3,590 lines of C by Lean's authors, which we trust the way we trust the compiler and which
  nobody here has reviewed.

  The count is made by `evm/scripts/header-share`, which compiles the same C again with line numbers
  in it. That changed the size of 8 of 3,539 functions, by 14 bytes between them. It counts code by
  the file it was compiled from, where the table above counts code and data by name and sets the
  modules' start-up code apart, so its total is not the sum of three rows there. Lean's standard
  library comes compiled and was not looked into.
- **Under the Lean, one thing is unsound, and a second was until the image of 15:19 UTC on
  2026-11-26.**
  - Seven of mathlib's start-up routines, which Jaune's modules pull in for the sake of proofs, are
    replaced with ones that do nothing. Code that read a constant one of them would have built would
    read memory nothing has written. That the test suites pass is the only evidence that no such code
    runs.
  - The program runs on a 64 MiB stack. Until that image nothing lay below it, and recursion past the
    end wrote into the image. Now the lowest 1 MiB is removed from the page tables before anything runs
    on the stack, and a stack overflow stops the machine with a line saying so. That is 199 lines of
    hand-written C, which copy the firmware's page tables and change them. It stopped a program that
    recurses without end under emulation, in a TDX VM on our own machine, and on Google Cloud. We have
    still not worked out how deep a hostile request can drive the recursion. What such a request can
    do now is stop the builder, which starts again only when someone starts it, with new keys.
- **Nothing stops the image's code from being written to or its data from being executed.** Apart from
  that megabyte under the stack, every page is as the firmware mapped it, and nothing here separates
  code from data. So a fault in the runtime's C, in the compiler, or in the firmware's own code is not
  contained by page permissions as it would be under an ordinary kernel. For the Lean code, Lean's own
  checks are the only protection.
- **No proof covers the builder.** Parts of the runtime have proofs: its big-number arithmetic, its
  UTF-8 decoding and its allocator (`Proofs.lean` gathers them). The network stack and the builder are
  tested, not proved. The cryptography is tested against OpenSSL's, the engine against Ethereum's own
  test suites (4,723 files) and against Jaune, and the blocks against reth's validator. That is
  evidence, not proof.

  The repository's CI builds the image and tests the tools around it. Since 2026-11-26 it also builds
  the builder's Lean and runs its own tests (the engine's parts against Jaune's, blocks checked and
  built on the fixtures, the pairings, TLS). Ethereum's suites, the image in a TDX VM and the runs of
  slots are run by hand on our own machine. The suites were not run again for every image. They were
  run for the image of 26 November, on the source it was built from (2026-11-27: all 4,723 files
  pass), and not again for the image of 7 December. The TLS and the cryptography under it were written here and have not been read by anyone who
  writes such code professionally.

## What a relying party trusts

On Google Cloud:

1. **Intel**: the processor, the TDX module and the quoting enclave. The processor's `RDRAND` is the
   only source of randomness the keys are generated from.
2. **Google's firmware.** It starts the guest and never goes away. It owns the page tables and the
   exception handlers for as long as the program runs, shares its address space, and could read its
   keys. It is measured (MRTD), Google signs a statement for that measurement, and we check the
   signature. For what the firmware actually does we have only Google's word, because nobody else
   builds it. On your own machine the firmware can be built from source, as we do on ours, and making
   it small would be the next reduction.

   Once the network card is up, the program still asks the firmware for three things:
   - To print a line on the console for each request served. The line has the request's status, how
     long it took and in what parts, how much went to how many relays and what each answered. For a
     block that sealed transactions were tried in, it leaves out the block's size, the parts of its
     time, and whether the transactions went in.
   - A counted delay of a millisecond when nothing has come from the network for a while.
   - Once a second, a read of two of the card's registers, which say whether the card has reset.

   Packets, the time and the request for a quote do not go through the firmware. Its timer is stopped
   when the program starts, so its code runs only when called or when the processor raises an
   exception (the [long threat model][long] covers each of these). That is on Google's card. On the virtio card of
   your own machine, each notification to the card that there is work for it goes through the firmware
   as well. None of this makes the firmware less trusted: it is in the same address space the whole
   time.
3. **The image**, which is measured into RTMR1 together with the partition table of the disk it starts
   from. Anyone can compute that value from the image file.
4. **Four certificate roots** built into the image for the relays' host names, and every authority
   under them.
5. **The toolchain**: the Lean compiler, the C compiler and linker that ship with it, and the prebuilt
   mathlib modules the image is linked against. The image came out as the same file on the two machines
   it has been built on. That shows the build is repeatable and says nothing about the toolchain.

Not trusted are the host (apart from its firmware, above), the cloud's network, and the feeder. Here is
what they can still do.

The feeder runs an ordinary node and gives the guest pending transactions, the parent block's header
and proofs of the state they touch. The guest checks every proof against the state root in that header.
It takes the header itself on the feeder's word: the guest does not know what the head of the chain is.

- The feeder can starve the builder, choose what it sees of the public mempool, and add transactions of
  its own.
- It names the slot, the proposer, the fee recipient, the time, the randomness and the withdrawals. The
  guest signs a bid for whatever it then builds, as often as it is asked. A block built on inputs that
  are not the chain's is for a relay to refuse.
- No request makes the guest sign anything but a bid for a block it has just built, and none returns
  the key. That is only as good as the code that parses the feeder's bytes. A fault there that let
  memory be read would give up the key. What is known to be unsound is listed above and under side
  channels.
- It can't read a transaction sealed to the guest, but it can still learn a lot about one.
  - Unless the sender supplies the proofs, the guest asks the feeder for them, so the feeder learns
    which accounts and storage slots the transaction touches.
  - The relays publish each bid's gas, value and transaction count, so the feeder can tell whether a
    sealed transaction went in and what it paid.
  - A feeder that works at it can find out what the transaction does without reading it. It chooses
    the other transactions in the block and may write them itself. A transaction of its own placed
    before the sealed one sets the state the sealed one runs in. One placed after reads what the sealed
    one changed. The relay's figures say how each fared. A few such blocks over a few slots can show
    which contract the transaction touched and which way and how far it moved a price, which is most
    of what a trade is hidden for. No ordering rule fixes this (the [long threat model][long] has the ones we
    thought through). None of this probing has been tried here. (Since this was written, a sealed
    transaction is tried before anything the feeder proposed and is left out if it would fail. The
    image of 7 December does both. In TDX on our own machine, against the test relay, 285 blocks held a
    sealed transaction. Its place was recorded for 265 of them, and it was first in each. Four that
    would fail were kept and left out of all 14 blocks built while they were held. None has been put to
    the guest on Google Cloud; `TODO.md` has it.
    The feeder still chooses what runs after, and what went into the blocks before.)
  - What sealing still keeps from such a feeder: the bytes and the signature, until the block is on
    chain. It also keeps the sender, unless the feeder is asked for the proofs, because the sender's
    account is then one of those it is asked to prove. And the transaction can't be changed, or built
    in after the last slot its sender named.
  - For a block it tried a sealed transaction in, the guest tells the feeder no header, no hash, no
    value, no count, and not whether the transaction went in. It does tell the feeder what each relay
    said and, for a transaction sealed without proofs, which accounts and storage slots it read that
    the request did not prove. The feeder also sees how long the round took.
  - A transaction sealed without proofs is run on whatever state the feeder proves, against a header
    that is the feeder's word. So a feeder can have it run on a state it made up, send the block
    nowhere, and see what the transaction reads there. A transaction sealed with its own proofs is run
    only on a block that the guest has itself checked to follow from its parent by the EVM's rules,
    and the guest does not report on it in that way. The feed that runs today does not show the guest
    on Google Cloud the chain's blocks, so there such a transaction is held and never built in. That
    path has run only on our own machine (the third block under "What it does").
- The relays are not in the trusted list, yet they read everything. The guest posts each whole block to
  them, including any sealed transaction in it, before a proposer has signed for it. That is true of
  every builder that bids through relays, and nothing here fixes it.
- The feeder also tells the guest the date, and the relays' certificates are judged at that date. A
  feeder that had a relay's expired certificate and its key could get it accepted.

**Compared with a builder that has its node inside**, for somebody deciding where to send a
transaction:

- The same in kind. Both ask the sender to trust a measured image, the firmware under it and Intel.
  Both are reached over a network their host controls, and the host can starve either.
- Less to trust here. What can read the transaction inside the TDX VM is the firmware and one program
  whose parts are listed above. It builds to the same file in minutes and can be checked against the
  running guest's quote. (It has been built on two machines, ours and one of GitHub's. Nobody outside
  the project has done it.) It has one port, no shell and no operator interface. At start-up it takes
  nothing from outside except which of two network cards it finds. To change what it does you have to
  run another image, with another measurement.
- More to trust here. A builder with its node inside puts a block together from a mempool that many
  feed, in an order of its own. Its host can add transactions to that mempool but can't place them.
  Here one machine outside chooses every other transaction in the block and may write them, which is
  what makes the probing described above cheap. And that builder follows the chain itself, where this
  one is told what the head is.
- So nothing here is new in kind. The claim is one of amount: how much has to be correct for a
  transaction to stay unread, against a price paid in what the machine outside can find out by
  probing. Which of the two matters more for a given sender is not for this report to say, and the
  second has not been measured.

## What it does

Each slot the guest is given pending transactions and proofs. It builds a block, signs the bid with a
BLS key generated inside the guest, and posts the block and bid to the relays over its own TLS
connections. It does that again about three times a second until about half a second after the slot
has begun, each time with what has arrived since.

Until 02:14 UTC on 2026-11-27 the answer to a slot's last bid was due 0.7 s before the slot. In the
half hour we looked at, the bids that proposers took had reached their relays about a second into the
slot (see the numbers below), and a relay accepts bids until it has handed a block over. A round took
about a second until 2026-11-26, three quarters of a second on the image of 15:19 UTC that day, and
half a second on the image of 19:15.

Since the image of 23:53 UTC on 2026-11-26 a round continues from the block the previous round built.
The guest keeps that block as it stood after its last transaction, along with the engine's state and
the data the state root was computed from. When the next request is for the same block and proposes
the same transactions plus more, the guest runs only the new ones, after those already in. A round that
continues can't come out with less than the one before it. A block that has passed half the block gas
limit is built from scratch again, ordered by what each transaction pays. So is a block the guest adds
a sealed transaction to: nothing computed from a sealed transaction is kept.

Since the image of 15:19 UTC on 2026-11-26 the guest keeps what a build request gave it: the proofs'
trie nodes, contract codes and headers, up to 16 MiB and then none of them, and who signed each
transaction of the last request. A round is then sent only what is new. In the 1,000 slots the current
image was tested with, that was 6% of the bytes the same rounds would have carried in full. Before that
image, the guest carried nothing from one build request to the next except its keys, its connections
and the sealed transactions.

Nothing kept is taken on trust. A node or a code is looked up by its hash, just as one in the request
is. The headers are checked to form a chain when they are given, and kept as checked. A signer is used
only for the exact signature it was recovered from. What does change is that a block now depends on the
requests before it as well as its own, and all of them come from the feeder.
The [long threat model][long] has the rest.

**What the feeder does today.** None of this is in the image, and all of it shapes the numbers.

- It proposes up to 400 pending transactions, best paying first. It leaves none out because of who sent
  it.
- It leaves out transactions that carry blobs, and those that call the point-evaluation and BLS12-381
  precompiled contracts, which the guest runs too slowly.
- It holds back a transaction that touches very many accounts or storage slots until a round has time
  for its proofs.
- A relay that answers 500 or more is left alone for ten minutes or longer. So is one whose answer of 400
  tells of a request of its own that failed.
- A relay that answers 429 is posted to no more often than every 1.3 s.
- A relay that refuses a block for an address on its blacklist, or because the slot's proposer has not
  named this builder, is sent nothing more on that head. The blocks still go to the other relays.
  (Flashbots' relay and Titan's refuse blocks that touch listed addresses: 126 such refusals in
  thirteen hours, in the record at the end.)
- The feed stops itself, for a person to look, when more than one answer in twenty over fifty slots is
  a refusal, or when its node judges more than one block in twenty not valid.

**Three blocks from our own machine.** Three blocks built in the guest are on mainnet from before the
move to Google Cloud. One (26463293) was built from the public mempool. Two (26465583, 26470277) each
contain a transaction that was sealed to the guest and that the feeder carried without seeing. All
three won because a test wallet paid the proposer 0.02 ETH, in a transaction the feeder signed and
proposed with the rest. The guest signs no payments. In both sealed cases the sender and the feeder
were one program on one machine, so they show that the parts fit together and say nothing about an
adversary. They were built on our own machine, where host and feeder are the same machine, by the
images of 2026-11-21 and 22.

**A fourth, paid for, from Google Cloud.** Block 26513991 was built in the TDX VM on Google Cloud by
the image of 26 November, and proposed: slot 15754002, 13:20:47 UTC on 2026-11-28, hash
`0x584d6d7822c32cdd7fa383f254038426fcc3c643565ec28edee3d3a8269ed0b2`, extra data `cluck`. It holds
107 transactions and used 45.7 million gas. Flashbots' relay and Titan's list it as delivered under
the builder key `0x96b099d9…928e3604`, which is in the table under "Check it yourself". Its quote was
published in `docs/live` while that guest ran, and is in this repository's history from before
2026-12-07.

It was taken because it was paid for, like the three before it. The owner told the feeder to add
0.01 ETH to the bids for five slots (the button the [long threat model][long] describes), and the first of the
five was taken. The bid was 0.01176 ETH, of which 0.01 was that payment. The payment is the block's
first transaction, signed by the feeder with the test wallet's key and proposed with the rest from the
public mempool. The guest signs no payments and can't tell one from any other transaction. Without the
payment the block was worth 0.00176 ETH, and the highest bid from anyone else in Titan's list for the
slot was 0.00422 ETH.

The slot was one of the few where the guest starts over on a large block. It had three rounds, not
twenty-five, and the last was answered 0.42 s before the slot began and, at Flashbots' relay, 1.03 s
before it. The next four slots' bids carried no payment, and the feed went on as before.

So relays pass on a block built in that guest on that cloud, a proposer signs it, and it is valid on
chain. That says nothing about whether such a block wins without a payment. There was no sealed
transaction in it.

**A fifth, with nothing paid for it.** Block 26532817 was taken at slot 15772880, 04:16:23 UTC on
2026-12-01: hash `0x1b5a5ebd62a3459ed161bf3f7d0911c7232bb0777228815f2b8056adf69d1fe7`, extra data
`cluck`, built on Google Cloud by the same image under the same key. It holds 156 transactions from
the public mempool and used 7.9 million gas. The bid was 0.00271 ETH, which is those transactions' fees
and nothing more. The button was not pressed, the feeder signed no payment, and the test wallet holds
what it held before. Of the four relays, the slot's proposer was registered only at Flashbots', and
Flashbots' public list names the block as delivered under the builder key. It was the last of the
slot's twenty-six rounds, and the relay's list has it received 0.65 s after the slot began.

Public data can't tell us why it was taken, and it was not because it was the best block. Flashbots'
list of the bids it received for that slot has 83, from fifteen keys. Ten of the other keys bid more
than this one at some time in the slot, up to 0.00310 ETH. Seven had a higher bid received before ours,
six of them within the 0.15 s before it. The list does not say when a bid passed the relay's
validation or when the proposer asked. Ours used 7.9 million gas where those seven used 19 to 30
million, and a smaller block may get through validation sooner. That would explain it, but it is a
guess.

So a block from this builder can be taken on its bid alone, with nobody paying for it. That does not
mean the builder competes. It is one slot out of the 29,650 this image had bid in by then. What its
blocks are worth next to the winning ones is under the numbers.

**A sixth, also with nothing paid for it.** Block 26569166 was taken at slot 15809343, 05:48:59 UTC on
2026-12-06: hash `0xd8c77112b8816751335fecfa55415089a409ed146d7dffa95ed20d325e069679`, extra data
`cluck`, built on Google Cloud by the same image under the same key. It holds 157 transactions from
the public mempool and used 23.8 million gas. The bid was 0.00196 ETH, which again is those
transactions' fees and nothing more. The button was not pressed and the feeder signed no payment. The
slot's proposer was registered only at Flashbots' of the four relays, and Flashbots' public list names
the block as delivered under the builder key. It was the last of the slot's fifteen rounds, and the
relay's list has it received 0.71 s after the slot began.

Again it was not the best block. Flashbots' list for that slot has 113 bids from nineteen keys.
Sixteen of the other eighteen bid more than ours at some time, up to 0.00240 ETH, and eight had a
higher bid received before ours. The highest bids came late, 1.8 to 1.9 s into the slot, and each used
nearly all of the block's 60 million gas where ours used 23.8 million. As with the fifth, public data
can't tell us why ours was taken.

That is two slots, five days apart, out of about 65,400 this image had bid in by then.

## Numbers

**What runs now, and the whole record.** The image of 7 December has bid since 16:48 UTC that day.
Its first day, to 16:46 UTC on the 8th (`evm/builder/tools/day.py` over the 24 records): 7,191 slots
went by and a bid was sent in 7,100, or 98.7%. In 89 no relay held a registration from the proposer,
one was built for with nothing sent, and one has no record. 162,093 blocks were sent, and every one
was judged valid afterwards. The relays gave 448,448 answers: 400,217 were 200, 48,100 were 202, 102
were refusals with 400 (83 of them after the slot had begun), 24 were 429, and five were 500 or more.
Another 26 posts had no answer. It did 25 rounds a slot at the median. No proposer took a block of it
in that day.

The image of 26 November bid from 23:53 UTC on 2026-11-26 to 16:39 on 12-07, and since 02:14 on the
27th its rounds continued into the slot. Its numbers, including a full day of them, are in the list
after this paragraph.

For all the images together, from 18:30 UTC on 2026-11-24 to 23:48 on the 26th:

- 15,991 slots went by and a bid was sent in 13,028.
- Of the 2,963 without a bid, 2,706 have no record: the feed was stopped (2,515 of them from 06:40 to
  15:03 on the 26th) or an image was being changed. In 201 no relay held a registration. In 54 a block
  was built and nothing sent. In two nothing was built.
- 83,410 blocks were sent. 83,377 were judged valid afterwards and 33 could not be judged (the guest
  showed the feeder no block then, and the last section says why). None was judged invalid.
- The relays gave 262,063 answers: 189,992 were 200, 71,707 were 202, 166 were refusals with 400, 75
  were 429, and 68 were 500 or more. Another 55 posts had no answer.
- No proposer took a block in that record. The three blocks on mainnet from that time (under "What it
  does") are from the days before it, built on our own machine and paid for.

The last section of this report goes through that record image by image. Its numbers are from images
that no longer run.

**The image of 26 November**, on Google Cloud (`c3-standard-4` with TDX, us-central1, about 23 cents
an hour), fed over the internet from a node 12 ms away, bidding at four relays with nothing paid for a
win:

- **All of it**, from 23:53 UTC on 2026-11-26 to 16:39 on 12-07 (`evm/builder/tools/day.py` over the
  264 records). 77,033 slots went by and a bid was sent in 75,691, or 98.3%. In 1,215 no relay held a
  registration from the proposer. 110 have no record: the feed was stopped or being moved. In 16 a
  block was built and nothing sent, and in one nothing was built. 1,658,597 blocks were sent, and every
  one was judged valid afterwards. The relays gave 4,568,539 answers: 4,106,072 were 200, 460,988 were
  202, 1,168 were refusals with 400 (979 of them after the slot had begun), 262 were 429, and 49 were
  500 or more. Another 422 posts had no answer. Proposers took three of its blocks (under "What it
  does").
- **All of it up to 04:54 UTC on 2026-12-01**, from 23:53 UTC on 2026-11-26 (`evm/builder/tools/day.py`
  over the 103 records). 30,304 slots went by and a bid was sent in 29,839, or 98.5%. In 461 no relay
  held a registration from the proposer, and four were built for with nothing sent. 668,411 blocks were
  sent, and every one was judged valid afterwards.
- **Its first hour there**, from 23:53 UTC on the 26th.
  - 300 slots went by and a bid was sent in 295, or 98.3%. In the other five no relay held a
    registration from the proposer. No slot was built for with nothing sent.
  - 5,795 blocks were built and 5,166 sent, and every one was judged valid afterwards. 5,388 of the
    rounds continued from the block before. No round ended after its slot began, and none was empty.
  - At the median there were 19 rounds a slot, a round took 0.34 s (one in ten took over 0.62 s), and
    the last bid was 0.80 s before the slot.
  - Of 14,339 answers, 13,174 were 200 and 1,164 were 202. One was 429 ("too many requests"), in the
    first minute, and that relay has been posted to less often since, in 2,373 of the rounds.
  - A 202 means the bid was under the relay's floor and the block was not checked. That a 200 means
    the relay ran the block rests on a few rows of two relays' lists that we looked at, as the record
    at the end says. So "valid" in this report is the verdict of the feeder's own node.
- **The first hour with its rounds continuing into the slot**, from 02:14 UTC on the 27th.
  - 300 slots, and a bid sent in 294. Five had no registration and one was the slot the feed began in.
  - 6,569 blocks were built and 6,082 sent, and every one was judged valid afterwards.
  - 284 rounds ended after their slot began, as they are now meant to, in 283 slots. There were 22
    rounds a slot, and the answer to the last bid was back 0.55 s after the slot began, at the median.
  - Of 16,932 answers, 15,356 were 200 and 1,574 were 202. One was 429 and one post had no answer. No
    relay refused a block for being late.
- **What relays say to a bid that arrives after the slot began**, 02:14 to 05:19 UTC on the 27th.
  - 889 rounds had their answers back after their slot began, most by 0.5 to 0.7 s and twelve by 1 to
    1.9 s. Of the 2,828 answers to them, 2,823 were 200 or 202, two posts had no answer, and three
    were 400.
  - Two of the three were for something else: a blacklisted address, and a proposer who takes blocks
    only from builders it names.
  - One was for being late. In slot 15744140 a bid whose answers were back 0.68 s after the slot began
    was told "submitted block is for past slot" by Ultrasound's relay and accepted by the other three.
    The feeder sends nothing more for a slot once a relay says so.
  - So in three hours no relay refused by the clock. (The next such refusal came at 09:46: Titan's
    relay said "late sim, already on next slot" to a bid whose answers were back 1.35 s after its slot
    began.)
- **A day of that**, 02:14 UTC on the 27th to 02:51 on the 28th, 24.6 hours in 25 runs of the feed
  (`builder/tools/day.py`).
  - 7,384 slots went by and a bid was sent in 7,277, or 98.6%. In 106 no relay held a registration
    from the proposer, and one was the slot the feed first began in. None has no record.
  - 174,950 blocks were built, 166,271 of them continuing from the block before, and 160,542 were
    sent. Every one was judged valid afterwards.
  - At the median there were 24 rounds a slot, a round took 0.35 s (one in ten took over 0.58 s), and
    the answer to the slot's last bid was back 0.54 s after the slot began.
  - Of 438,503 answers, 401,107 were 200 and 37,267 were 202. 82 were refusals and 47 posts had no
    answer.
  - The refusals: 25 were 429 ("too many requests"). 23 were "builder not in proposer's trusted list"
    and five were "blacklisted address", which are about the proposer and the block. 13 said the slot
    was past. Four were "payload attributes not (yet) known" and two "could not find parent block".
    Ten were 500 or more.
  - The 13 are all the refusals for being late in the day. Eight were from Titan's relay, each to a
    bid whose answers were back 1.3 s or more after its slot began. Five were from two other relays at
    0.42 to 0.68 s, in four slots. Of the 912 rounds whose answers were back 0.7 to 1 s after the slot
    began, none was refused that way.
  - In three slots besides the one the feed began in, the last round came out empty and the slot's bid
    was an earlier one. 89 slots (1.2%) had a block past half the gas limit, which the guest builds
    from scratch each round, and those had six rounds at the median.
  - No proposer took a block, and nothing was paid for one. (The feeder can add a payment to the
    proposer to a slot's blocks when its owner tells it to, as the [long threat model][long] says. From 15:52 it
    ran with that ability, and was not told to use it.)
- **Before it went there, 1,000 slots on our own machine**, in a TDX VM against the test relay, from
  20:19 to 23:39 UTC on the 26th. This was the image's twin for that relay: the same code except for
  the list of relays and their certificate roots, so a different file with a different measurement.
  - A block was sent in 998 slots. The two without had one round each, of 10.5 MB after 7 s of
    gathering proofs for more than 900 accounts. One block came out empty, and the guest held the
    other back because a transaction ran it 0.6 s past the time the request allowed.
  - Of 34,298 rounds, 34,294 gave a block, and the node there judged every one valid. Four were a
    head's first round with a witness that fell short, and gave no block. 32,984 rounds continued from
    the block before.
  - At the median there were 36 rounds a slot and a round took 0.18 s, 0.05 s of it in the guest. The
    image before it had 14 rounds a slot in the same test.
  - One round ended after its slot began, by 1.15 s. Its request was 8.7 MB and took the feeder 3.2 s
    to gather. The slot's bid before it was 2.9 s before the slot.
  - In two more slots the last round came out empty, because the block had passed half a block's gas
    and was built from scratch with too little time left. The slot's earlier bid stood.
- **And 300 slots on a test machine on Google Cloud**, fed over the internet with no relay. There was
  a block in every slot. 3,363 of 3,364 rounds were built and judged valid, and 3,024 continued. A
  round took 0.30 s where the image of 15:19 took 0.89 s in the same kind of run, and the feeder's wait
  for the guest was 0.14 s of it where it had been 0.50. (The image of 19:15 was not run that way.)
- **The same 74 requests put to three images in a TDX VM.** By the guest's own count a request took
  240 ms on the image of 15:19, 108 ms on the image of 19:15, and on this one 84 ms built from scratch
  and 34 ms continuing. Of the 34 ms, at the median of each part: 1 to read the request, 12 up to the
  last transaction, 13 to finish the block (mostly the state root) and 9 to sign.

**Against the blocks proposers took.** The relays' public lists give what each taken block paid. We
measured this twelve times, over up to 6,290 slots a relay listed each time. Ours was 18% to 45% of
theirs at the median, and 4.5% to 31% summed. Here are nine of them, the largest and the latest:

- From Google Cloud over a day, with the rounds continuing into the slot (02:14 UTC on the 27th to
  02:51 on the 28th; 6,290 slots a relay listed of the 7,276 bid in, `builder/tools/gapday.py`): ours
  was 45% of theirs at the median and 13% summed. The taken blocks paid 0.0065 ETH at the median and
  166 ETH in all, and ours 0.0028 and 21. In one slot ours was worth more, 0.00555 ETH against
  0.00549, and the proposer took the other block, through a relay this builder does not post to. With
  0.005 ETH added, ours would have been above the taken block in 66% of the slots, and with 0.01 ETH
  in 82%. That is calculated. No bid was made with anything added.
- From Google Cloud on the image of 26 November (its first hour, from 23:53 UTC on 2026-11-26;
  255 slots a relay listed): ours was 41% of theirs at the median and 30% summed, 90% at best and
  never more. The taken blocks of that hour paid 0.004 ETH at the median, which is little. One hour
  does not show that three rounds a second earn more than one did.
- The same image with the rounds continuing into the slot (02:14 to 03:14 UTC on the 27th, 250 slots a
  relay listed): 32% at the median and 10% summed, 80% at best. At the median the taken blocks paid
  twice what they had two hours before and ours 1.4 times. Summed, theirs came to 7.0 ETH where it had
  been 1.5, and ours to 0.72 where it had been 0.45. A few slots made up most of theirs.
- From Google Cloud at the real relays (the hour from 04:28 UTC on 2026-11-25, 267 slots for which a
  relay listed what the proposer was paid): ours was 34% of theirs at the median and 31% summed, 80%
  at best and never more.
- From Google Cloud again, on the image of 17:12 on the 25th (23:12 UTC on 2026-11-25 to 01:46 on the
  26th, 651 slots a relay listed): 32% at the median and 11% summed, 85% at best and never more.
- On our own machine against the test relay (2026-11-22 and 23, three runs of 1,000 slots): 29%, 27%
  and 29% at the median, and 19% and 17% summed in the first two. The third was not summed.
- On our own machine at the real relays (2026-11-24, 253 slots): 18% at the median and 4.5% summed, in
  an hour when the taken blocks were worth twice what they had been the night before.

**When the bids are made.** A relay's public list says when it received each bid.

- *When the winning bids arrive.* We looked at 150 slots in a row (01:00 to 01:30 UTC on 2026-11-27,
  one half hour). 130 had a block taken through a relay, and 88 of those had a time for the bid that
  was taken (56 from Titan's list, 25 from Ultrasound's, six from Aestus', one from Flashbots'). None
  had reached its relay before the slot began, three had by 0.85 s after it, and the median was 1.07 s
  after. That is when the relay had the bid. The proposer asked some time after, and that time is not
  listed.
- *Where ours were before 02:14 on the 27th.* The answer to our last bid was due 0.7 s before the slot
  and came 0.8 s before it at the median. A relay has a bid about 0.2 s before its answer is back, so
  the bid was there a second before the slot. That means every comparison above except the one from
  02:14 is of a block made about two seconds sooner than the one it is measured against.
- *Where they were after.* Since then the last of ours that Flashbots' relay lists reached it 0.37 s
  after the slot began, at the median of 57 slots we looked up.
- *What going later is worth.* We measure that inside each slot, where the hour's prices cancel out.
  Over 283 slots of the first hour after 02:14, the slot's last block paid 11% more, summed, than the
  last one that would have been sent under the old rule (8.8% at the median; the two blocks were 1.5 s
  apart). Over 7,234 slots of the whole day from 02:14 it paid 12% more (9.9% at the median, with a
  quarter of the slots under 4.8% and a quarter over 17.7%). So going that much later is worth about a
  tenth.
- *Looked up again that day.* In 86 slots from three hours of that day (from 05:14, 13:13 and 22:52),
  the last of ours that Flashbots' or Ultrasound's relay lists reached it 0.40 s after the slot began
  at the median. The 45 taken bids with a time reached their relays 1.02 s after it, four of them by
  0.85 s and none before the slot. So ours still ended half a second or more before most of the taken
  bids were in.
- *0.3 s later still.* Since 02:58 UTC on the 28th the rounds continue 0.3 s longer. Over the ten hours
  that followed (a bid in 2,949 of 2,996 slots) the answer to a slot's last bid came 0.84 s after the
  slot began at the median. By the same count the last block paid 15.3% more, summed (11.8% at the
  median), where the same ten hours of the day before gave 12.0% and 9.9%. That is about three points
  of the bid for 0.3 s. It bid in the same share of slots and every block sent was judged valid.
- *What that cost.* In 26 slots a relay refused the last block for arriving after the slot was over,
  against three such refusals in the same hours the day before. 22 of the 26 were rounds whose answers
  came 1.15 s or more after the slot began. The bids before them in those slots stood.
- *Where that leaves ours.* In 40 slots we looked up, the last of ours that a relay lists reached it
  0.63 s after the slot began, and the 21 taken bids with a time reached theirs 1.31 s after. Ours
  still end before most of the taken bids are in. We have not tried going later than that.

**What it is missing.** The summed figure is the more honest one. The slots that pay well are far above
the median, and those are where ours falls furthest behind.

We looked at what the taken blocks held that was public one second before the slot. "Public" means in
the mempool of the one node that feeds the builder. Ours held 84% to 91% of it by fees summed over a
run, and 89% to 94% at the median (four runs on our own machine). From Google Cloud it held 86% summed
and 90% at the median (600 slots from 23:50 UTC on 2026-11-25, with the last block ready 0.78 s before
the slot; of what was public three seconds before, 95% and 99%). So most of what it lacks was not
public as that node saw it, and some of it was public and not taken.

In those 600 slots, the fees that were public by the slot's start and that ours lacked came to
0.31 ETH. Seven tenths of it became public in the last two seconds, after the slot's last round had
begun (a median 2.0 s before the slot). The rest was public earlier and was left out. Of what was
public half a second or more before the last round began (0.06 ETH), a third carried blobs, a third
was in slots whose last round came to nothing (below, under "What is not done"), and a third was left
out by the limits on a round's time and size.

Against that, the taken blocks of those hours paid their proposers 13 ETH. That count stops at the
slot's start, which the previous part shows is a second before the taken bids were in, and what became
public in that second is not in it. With that caveat: of what the taken blocks paid, little was in this
one node's mempool for a builder of this kind to take, sooner or later.

**How fast the parts are**, on the image of 26 November.

- By the guest's own count, on the machine it was developed on, a block that continues from the one
  before takes it 34 ms and one built from scratch 84 ms. (These are the same 74 requests. The images
  of 19:15 and 15:19 on the 26th took 108 and 240 ms over them, and the images of the 25th about a
  third of a second over requests of their day.)
- From the feeder on Google Cloud, in the first hour, a round took 0.34 s at the median. Asking the
  guest is 0.21 s of that: the request crossing the internet (56 kB at the median, 0.1 MB in a slot's
  last round and 0.3 MB in its first), the build, and the posts to the relays with their answers. The
  rest is the feeder finding and tracing transactions and fetching their proofs.
- A post to four relays takes 0.07 s on connections the guest keeps open. reth imports a block in
  0.04 s.

## Check it yourself

A relay lists every bid it receives along with the key that signed it. The guest states in a TDX quote
that the key is its own. So you can follow a bid back to source code using nothing from us but this
repository:

1. **The bid.** Ask a relay for the bids under the builder's key.
   [`docs/live/builder.txt`](docs/live/builder.txt) has the key and a link. Flashbots, Ultrasound and
   Aestus list them. Titan gave no answer when we asked.
2. **The key belongs to the guest.** `docs/live/builder.quote` is the guest's answer to "what is your
   key", quoted by the machine it runs on. <https://posix4e.github.io/cluck/live.html> checks it in a
   browser. A page can only go so far: it takes the image's measurement from a file we publish.
3. **The guest is this program, on Google's firmware.** Build the image from the commit named in
   `docs/live/builder.txt`, in a checkout of its own. The record is written after the commit it names,
   so the files under `docs/live` at that commit describe the previous guest. Take the record, the
   quote and the script from the newest checkout. (The commands are under "Reproduce it".)
   `scripts/gce-check` checks five things:
   - that the quote's signatures lead to Intel's root;
   - that Intel, asked today, says the platform's microcode, TDX module and quoting enclave are up to
     date and has revoked none of the certificates;
   - that RTMR1 in the quote is what Google's firmware measures for that image file;
   - that Google signed the firmware in MRTD;
   - that the quote commits to that key.
4. **The program is this source.** The image's SHA-256 is in `docs/live/builder.txt`. Built from
   scratch on a GitHub runner, from the commit named there, it is the same file byte for byte, and the
   guest's quote passes those checks against the file built there. The workflow is
   [`image.yml`](.github/workflows/image.yml). Anyone can see [its runs][image-runs] and whether each
   passed. GitHub shows a run's log, with the hashes in it, to anyone who is signed in. The workflow
   runs again whenever the files under `docs/live` change.

**The keys it has bid under.** A guest generates its key when it starts, so each start on Google Cloud
has had a different one. The table has all eleven since the first bid from there, with the first and
last slot a bid was sent under each and its time (UTC, November 2026). It comes from the feed's
records, by `evm/builder/tools/keys.py`.

A relay's public list of the blocks it received for a slot
(`/relay/v1/data/bidtraces/builder_blocks_received?slot=`) has rows with these keys in
`builder_pubkey`. We looked up one slot each for the first key, the ninth and the last. Flashbots' list
had all three, and Aestus' had two of the three (for the third slot it lists nothing from anyone). How
long a relay keeps that list is up to the relay. Only the last key has its quote published here, so you
have only our word that the eleven before it belonged to a guest. What the lists do confirm is what was
bid under them.

| Key | First bid | Last bid | Slots bid in |
|---|---|---|---|
| `0x85cbb82a2f9a25ff1220b164e68977cd10fbe643c3fe0828d5eb8c3ef2a47bc786e4c6d859438e3d0be39ddfe5643258` | 15726753, 11-24 18:30 | 15727166, 11-24 19:53 | 406 |
| `0x94ab682bd1c6938cb037dc5677593ec103fef1ceec5068aaa4dbba28366fa023144f15273359e21fba3558997e91ce20` | 15727192, 11-24 19:58 | 15728088, 11-24 22:57 | 885 |
| `0xb24238012deaafaabb33383829c79fa1eea5fac9f9051060ffe32f6a2d491603b7c82195fa3d6b31b0db0f748ca2f661` | 15728092, 11-24 22:58 | 15728391, 11-24 23:58 | 295 |
| `0x820f042ab980414482dd6d8421c8a975e4594c22369fdcef50351ee359412ee1be4292c424462ad4b81db47da8e09bd9` | 15728395, 11-24 23:59 | 15728993, 11-25 01:58 | 584 |
| `0x999e5d1ebf3f8fc6c5a3de2e59ed8f659b2a3adc5d83d936a24bc29d64e20ce12976948107551a3021a77e6e4b9a7703` | 15728997, 11-25 01:59 | 15729714, 11-25 04:23 | 703 |
| `0x928980a909925197c1cd07b1ebdc451c7297cb529df3382b038a88d2d9dd1c8eef5b6a2f6fe91f339a5cd7758f9ff6e8` | 15729739, 11-25 04:28 | 15732215, 11-25 12:43 | 2,427 |
| `0x894ed5e6c7a96a91cbfbb0ec8e35801e6d16ff1177f4143e89dc82010f0820e1106816b16005d808c41ba16dfd463d72` | 15732239, 11-25 12:48 | 15733526, 11-25 17:05 | 1,254 |
| `0xad9525cc5a6bb1309158387b2f018f1e9001e1eb82d21791ed94dcd06a5a3177da679e244148fc334cdfcd9111501e4f` | 15733563, 11-25 17:12 | 15740171, 11-26 15:14 | 4,012 |
| `0xac318193e0b77b32c167bbb0ae6fa37c50c29cae567ba6db18f2f6b7ec81fd38c60f197b50ed273a4bcdea55bbc7635a` | 15740197, 11-26 15:19 | 15741351, 11-26 19:10 | 1,144 |
| `0xb46fe0fe7332bf88bc9ee36536e325bf81de98508421f50eb505cadb1f33ef736da1400bc07663874f612e0ce378f826` | 15741375, 11-26 19:15 | 15742742, 11-26 23:48 | 1,311 |
| `0x96b099d9343e6b97e8bbfd3f9e9bd4f8c0791e921e679d89d855c30cb58712c0b1bb447bf84560c6ed55b970928e3604` | 15742766, 11-26 23:53 | 15819798, 12-07 16:39 | 75,691 |
| `0xb65948f6f061cf787c9f63c06fd0615919045fe0e5f68361da70b09275bc7d2dd53eb0d3fc96cc915e6fbee6f335f987` | 15819839, 12-07 16:48 | running | |

Where this is weaker than it looks:

- The image has been built on two machines, ours and GitHub's (Ubuntu 26.04 and 24.04), with the same
  Lean release, whose compilers do all the compiling, and the same prebuilt mathlib modules, fetched
  from mathlib's cache. Nobody here has built either of those from source.
- Intel's verdict on the platform (its TCB status, and the certificate revocation lists) is fetched by
  `scripts/tdx-standing`. We wrote that script and tested it against Intel's answers from one day. It
  has not been compared with Intel's own verification library. The page in the browser does not ask
  Intel at all. Nothing checks whether Google has withdrawn a statement since it was signed.
- RTMR0, the machine's configuration as the firmware measured it, was the same on every start we saw.
  It is not derived from anything.
- The guest's port is plain TCP with no authentication. Google firewall rules let in two senders: the
  feeder's address, and the machine the door runs on. Anyone who can send from either, or who sits in
  between, can do what the feeder can.
- A program sits in front of the port for everybody else. It passes on only requests for a key with its
  quote, and sealed transactions (`evm/builder/door`, at the address in `docs/live/door.json` since
  2026-11-25). Through it anybody can have a quote made for random bytes of their own, which
  <https://posix4e.github.io/cluck/send.html> does before it seals anything. The door runs on an
  ordinary Google machine that nobody measures and that could ask the guest anything the feeder can.
  No transaction from a stranger has come through it yet, and none has landed.
- While the guest holds a sealed transaction it shows the feeder none of its blocks, so the feeder's
  node can't say whether they were valid. Anybody can now cause that, for an hour per message. For
  those blocks the relays' answers are all there is. In the door's first hour that was 33 of 1,077
  bids, all while this project's own test messages were held.
- A guest that restarts has new keys, and the record here is written by hand after a start. The feeder
  reports when the two differ. Until someone acts on that, the page in step 2 names a key the guest no
  longer has, as it did for more than three hours in the night of 2026-11-24.

## What is not done

- **It does not win.** Two blocks were taken unpaid in some 65,400 slots bid in, and by the relay's
  lists neither was the best bid for its slot (under "What it does"). It has no private order flow, no
  bundles, no blobs, and pays the proposer nothing beyond what the block earns. None of those is shown
  here. Bundles and a payment signed inside would mean new code inside, and we have not measured how
  much.
- **Nobody has tested what the feeder can learn about a sealed transaction.** The feeder does not see
  a sealed transaction's bytes. It does choose the rest of each block the transaction is tried in, as
  often as it likes, and for each such block it is told what is listed under "What a relying party
  trusts". How much that gives away has not been tried, and the one to try it should be somebody other
  than the feeder. Until then the claim is the narrow one at the top.
- **It is not fast.** It uses one core, builds one block at a time, and takes a third of a second per
  round. Its last bid of a slot reaches a relay about 0.6 s after the slot begins (0.4 s until
  2026-11-28). Of 88 taken bids we looked up, 85 reached theirs later than 0.85 s after (under the
  numbers). Of the three blocks of its own that proposers took from Google Cloud, one was paid for and
  the other two were not the highest bid the relay lists for their slots (under "What it does").
- **A slot's last round can come to nothing, and the bid before it then stands.** A slot's last round
  is started as late as will fit. On earlier images its block sometimes came out empty and was held
  back, and the slot's last bid was then about three seconds old. That happened in one slot in twenty
  on the image of 17:12 UTC on 2026-11-25, and in one in 36 on the image of 19:15 on the 26th. The
  current image is sent only what it has not already been sent and continues from the block before. In
  its first 1,095 slots at the relays, the only two such slots were ones that an hourly run of the
  feed began in, and in 1,000 slots on our own machine three had such a last round. What remains: a
  block past half a block's gas, and a block with a sealed transaction in it, are still built from
  scratch every round. (How it came to this is in the record at the end.)
- **A full mempool, or one slow transaction, has kept it from bidding, and may again.** The feeder
  takes at most 400 transactions from its node's mempool, gives a round no more than fits its time,
  and leaves out transactions that call the point-evaluation and BLS12-381 precompiled contracts.
  That arithmetic is still Jaune's (the third-party EVM in Lean named under "What is inside"), on
  numbers of any size, and one such call cost the guest 3 s.

  The guest also has a limit of its own, so that this does not depend on the feeder. A table says what
  each precompiled contract costs in time for its input, from measurements on the guest's runtime. A
  transaction in a block being built gets a quarter of a second of that time. A call that there is no
  time left for fails without being run, and the transaction is left out.

  What that leaves open: the table is an estimate, and for four BLS12-381 contracts it is a guess set
  above the measured ones. Work outside precompiled contracts is bounded by gas alone, which we have
  not measured against time. A transaction that is left out costs its quarter second again every
  round, because the feeder is not told. And transactions that need those contracts for longer than
  that are still not built in at all. (What happened, and what was tried, is in the record at the
  end.)
- **When the proposer's own account spends in the block, it does not bid.** A block's value is counted
  as what the proposer's fee recipient holds after the block minus what it held before, and the block
  names that account as the one fees go to. The guest makes no payment transaction, and there is none
  at all in what runs today.

  In slot 15734425 (19:38 UTC on 2026-11-25) that account sent 0.06 ETH of its own in a transaction
  that was in the public mempool. This builder put it in, as it puts in any transaction. The account
  ended the block with less than it began with, so nine valid blocks of up to 72 transactions counted
  as paying nothing and were not sent. That was one slot of the 8,690 built for from Google Cloud by
  then. It has not been counted since. A smaller spend would not stop a bid but would make it too low,
  and we have not counted how often that happened. The fixes are a payment signed inside, or leaving
  that account's transactions out. Neither is done.
- **After a slot with no block it has bid once.** The feeder used to ask for a block only when the
  chain had a new one. So when a proposer proposed nothing, this builder sat out the next slot: three
  slots in a thousand in the run on our machine on the code of 12:47, and the same in every number
  before it.

  Since 12:28 UTC on 2026-11-25 the feeder builds for the next slot on the same parent once a slot has
  gone some seconds with no block. We tested that by pretending slots were empty (115 blocks, all
  valid by reth's validator). That afternoon a slot stayed empty while the builder on Google Cloud was
  bidding (15732467). It built three blocks for the slot after, and all four relays answered 200 to
  the first two. One slot is not a rate. (In the run on our machine on the image of 17:12 two slots
  were empty, and a block was sent for the slot after each.)

  A block that arrives late looks the same as none until it arrives. The wait was four seconds at
  first. Blocks become the head at the feeder's node later than that once in 29, nearly always an
  epoch's first block, and in three hours nine bids on the old parent drew the thirteen refusals
  described in the record at the end. The wait is now seven seconds, and the feeder looks once more
  for a late block before it asks the guest. About one head in 370 is later than that. For those a
  bid on the old parent can still go out, and a relay that has the late block refuses it.
- **One feeder, at somebody's home.** When that machine or its link stops, the builder stops.
- **Side channels.** The key's field arithmetic was written to take the same steps whatever the key,
  and a script reads its machine code for conditional jumps (`evm/scripts/check-secret-code`). The
  curve arithmetic above it is not checked that way, nothing was measured on a running guest, and no
  other code here was written with that care. Firmware shares the guest's address space.
- **The one port is not all that answers.** One TCP port listens. The guest also answers ARP, pings
  and IPv6 neighbour discovery, reassembles fragments, and reads DNS answers and everything the relays
  send. All of that is Lean. None of it is proved.
- **Certificates** are not checked for revocation, and the date they are judged at is the feeder's
  word.
- **All of the code is young, and nobody else has read it.** The repository's first commit is from
  2026-11-16. `evm/` began on the 19th as a service that checks blocks. Building blocks, signing bids
  and the engine that runs the transactions are from the 21st. The TCP was rewritten and the driver
  for Google's card written in the week of these numbers. Nobody outside the project has reviewed any
  of it. The code that parses the feeder's requests and bytes from the network is tested on what was
  written for it and on what mainnet sent. None of it has been fuzzed.
- **The network card is trusted more than it needs to be.** The drivers bound what a card's answers
  can make them do, but they have not been tested against a card that misbehaves on purpose. One write
  to a register of Google's card relies on the firmware's word for where the register is, with nothing
  to catch a wrong answer.
- **Out of memory, the guest stops**, and a guest that restarts has new keys. Its heap is 512 MiB.
  What is held for unfinished requests is bounded. A single request of the largest size allowed
  (32 MiB) has not been tried.

## Reproduce it

You need Linux on x86-64 (`scripts/build-efi` builds nowhere else) and Lean installed through
[elan](https://github.com/leanprover/elan). elan fetches the release named in `lean-toolchain`, along
with the C compiler and linker that are used. To check a quote you also need `node`, `openssl`,
`dosfstools`, `mtools` and `gdisk`, and a network that can reach Intel and Google.

**Build the image:**

    git clone https://github.com/posix4e/cluck && cd cluck/evm
    # fetch mathlib's prebuilt modules first: the command is in evm/README.md
    lake build
    scripts/build-efi tdx                 # .lake/build/efi/tdx/evm-os/BOOTX64.EFI

**Build the exact file that is running, and run the check in step 3 above.** The record names a commit
older than the one it is written in. So the image is built in a second checkout and checked from the
first, which is what `image.yml` does:

    cd cluck                                         # the newest commit: the record, the quote, the script
    git worktree add ../cluck-running COMMIT         # COMMIT as docs/live/builder.txt names it
    (cd ../cluck-running/evm && lake build && scripts/build-efi tdx)        # mathlib's modules first, as above
    scripts/gce-check ../cluck-running/evm/.lake/build/efi/tdx/evm-os/BOOTX64.EFI docs/live/builder.quote KEY CHALLENGE

`docs/live/builder.txt` gives the key and the challenge, in a ready-made command.

**Run it on your own TDX machine.** You need a QEMU that can start TDX VMs and a TDVF built from source
(see `TDX.md`). `SILO_TDVF` names the firmware file, and `SILO_TDX_QGS` names the socket of the
machine's quoting service, without which no quote is made:

    scripts/run-fixtures tdx --key        # starts it, asks, checks the answers

**Run it on Google Cloud.** `SILO_GCE_BUCKET=BUCKET ../scripts/gce-try NAME BOOTX64.EFI` starts the same
file on a TDX machine. That costs money until the machine is deleted. It needs `gcloud`, signed in, and
a storage bucket for the disk.

The guest takes the address 10.0.2.15 with its gateway at 10.0.2.1. So it needs a subnet of
10.0.2.0/24, a public address, and a firewall rule that lets the feeder reach TCP 5005. The comment at
the top of the script says how to supply each. A project's `default` network there also lets anyone
reach every machine by ICMP and on TCP 22 and 3389, and a second rule has to close that
(the [long threat model][long] says what was open here, and until when). Given a network tag in `SILO_GCE_TAGS` and
the feeder's address as a range in `SILO_GCE_FROM` (203.0.113.7/32), the script creates both rules
(`../scripts/gce-wall`) and lists every rule that can still let something reach the machine.

**Feed it.** You need a synced reth with the `txpool`, `flashbots` and `debug` APIs and the patch in
`evm/builder/reth-state-witness.patch` (made for reth 2.11.0; the comment at its top says how to build),
and a beacon node. The feed looks for them at `SHADOW_RPC` and `SHADOW_BEACON`, which default to
`http://127.0.0.1:8545` and `http://127.0.0.1:5052`. The feeder is Python 3, and it should have the
`Cryptodome` module (`python3-pycryptodome` on Ubuntu). Without it the feeder starts `openssl` once
for every hash, and when ours ran that way it got through about a quarter fewer rounds in a slot:

    builder/feed ADDRESS DIR --hold       # ADDRESS is the guest's, HOST[:PORT]. It builds every slot
                                          # and posts nothing; without --hold it bids

The scripts named in this report are in the newest commit. An older commit, such as the one a record
names, may not have all of them.

## The record, image by image

This is what the images before that of 26 November did, kept as the record of how the builder got to
where it is. Nothing here is about that image or the one running unless it says so. The items are in the order
they were written, which is not strictly the order of time. They do not add up to the whole record
given under the numbers: the hours from 15:07 to 17:05 UTC on the 25th and from 15:03 to 15:19 on the
26th, about 560 slots, are in those totals and have no item here.

**On Google Cloud** (`c3-standard-4` with TDX, us-central1), fed over the internet from a node 12 ms
away, bidding at four relays with nothing paid for a win:

- It has bid since 2026-11-24 18:30 UTC, except from 06:40 to 15:03 on the 26th and for the minutes of
  each change of image. Up to the image of 26 November, that was two and a quarter days, which is not
  a long record. **Every number in this list is from an image that no longer runs, except where a line
  says "since".**
- **Everything up to 15:04 UTC on the 25th.**
  - 6,167 slots went by and a bid of ours was sent to a relay in 5,973 of them, or 96.9%. About half of
    those slots, the ones up to 04:27 on the 25th, were on images of 4.9 MB that still held Jaune's
    interpreter. The rest were on images of 4.0 MB.
  - Of the 194 without a bid: in 89 no relay held a registration from the slot's proposer, so there
    was nobody to send to. 71 were three changes of image, 23 or 24 slots each. Seven were the three
    resets by Google's host (below), two or three slots each. 14 followed a slot with no block, for
    which nothing was built then (under "What is not done"). Twelve were built and not sent: five of
    them in the full mempool of 07:39, and seven with one block that paid nothing, which the guest does
    not send (five of those were the first slot after a start). One has no record and we found no
    reason. (`evm/builder/tools/day.py` counts these from the feed's records.)
  - 30,132 bids were sent. Every one was judged valid afterwards by reth's validator on the feeder
    (none was left unjudged), and eight had their round end after the slot began.
  - Valid there means that the block, run on the parent it names, comes to what its header says. It
    does not mean the parent was still the head of the chain or that the randomness was the slot's.
    Nine of these blocks drew thirteen refusals from relays for those reasons (below).
  - In that time the guest started seven times, each time with new keys: the first start, three
    changes of image, and the three resets.
- **What the relays answered** to all of that: 97,241 answers. (A block goes only to the relays that
  hold the proposer's registration, so to fewer than four on average.) 66,460 were 200 and 30,666 were
  202. A 202 means the bid was below the relay's floor and the block was not checked, so at most the
  200s say a relay ran the block. The evidence that they do is thin. We looked at a few rows each of
  Flashbots' and Ultrasound's public lists, which gave these bids with `optimistic_submission` false.
  We did not look at Aestus' or Titan's. 27 posts had no answer in the 1.5 s allowed.
- **What they refused**: 26 answers of 400.
  - Eight were "unknown parent hash" and five were about the randomness. All thirteen were for blocks
    built on the old parent when a block arrived late, a fault of the feeder's that is described under
    "What is not done".
  - Seven were "builder not in proposer's trusted list", from Aestus, which is a proposer's choice.
  - Three were "payload attributes not (yet) known", from Flashbots.
  - One was "submission for wrong slot".
  - Two, for two blocks of one slot, were "block accesses blacklisted address", from Titan. This
    builder leaves no transaction out because of who sent it.

  Before Google Cloud, on 2026-11-24, relays refused three blocks that paid nothing. The guest has
  since refused to send such a block.
- **And one relay said it could not serve.** Ultrasound's answered 503 to every post in three separate
  minutes on the 25th, 60 answers, while listing other builders' bids for the same slots. We do not
  know why. At that time the feed stopped itself when more than one answer in twenty was not a 200 or
  202, and it stopped at 15:04. It was started again at 15:07 with a rule that leaves such a relay
  alone for ten minutes or longer and carries on with the others. What stops it now is more than one
  refusal in twenty answers (an answer of 500 or more does not count as one), or more than one block in
  twenty that its node does not judge valid. (Two more answers, a 500 and a 520, came from other
  relays, once each.)
- **On the image of 17:12 UTC on the 25th, up to 06:40 on the 26th.** This image had a limit on the
  work one transaction may cost (under "What is not done").
  - 4,037 slots went by and a bid was sent in 3,964 of them, or 98.2%. Of the 73 without: in 65 no
    relay held a registration from the proposer, seven were built and not sent, and one was asked for
    and not built.
  - 24,938 bids were sent. 24,905 were judged valid afterwards. The other 33 were not judged, because
    the guest shows the feeder no block while it holds a sealed message, and for six slots it held
    made-up ones that we handed in through the public door to test it. Five rounds ended after their
    slot began.
  - At the median there were seven rounds a slot and the last bid was 0.78 s before the slot.
  - Of 79,396 answers, 55,287 were 200 and 23,958 were 202. 20 posts had no answer, and three answers
    were 500 or 503.
- **Two relays refuse blocks that touch blacklisted addresses, and that stopped the feed.** 126 answers
  of 400 in that time said "block accesses blacklisted address", for four addresses, from Flashbots'
  relay and Titan's. Ultrasound's and Aestus' accepted the same blocks. (Two more 400s were for other
  things.) These stayed under one answer in twenty until 06:38 on the 26th. In the two minutes from
  then 64 came, for blocks of six slots, and the feeder stopped itself by its own rule.

  The feeder was then changed so that a relay that refuses a block for this is sent nothing more on
  that head, and it was started again with that rule at 15:03 UTC the same day. Such transactions are
  not left out: the blocks that hold them still go to the relays that accept them. From then to 23:48
  that day no relay refused a block for this.
- **On the image of 15:19 to 19:10 UTC on the 26th.** This was the first image with the guard under its
  stack, and the first that kept what a request gave it.
  - 1,155 slots went by and a bid was sent in 1,144, or 99.0%. In the other 11 no relay held a
    registration from the proposer.
  - 9,281 bids were sent, and every one was judged valid afterwards. No round ended after its slot
    began.
  - At the median there were eight rounds a slot and the last bid was 0.75 s before the slot.
  - Of 29,646 answers, 22,252 were 200 and 7,320 were 202. Three posts had no answer and one answer
    was 503.
- **One relay says it is posted to too often.** The other 70 answers in those hours were 429, "too many
  requests". All were from Ultrasound's relay and all came after 17:19, when a change to the feeder
  brought a round down from 0.95 s to 0.76 s. They never came before a slot's seventh round, and then
  came to every other one, which is what a limit of about one block a second looks like.

  The feeder now posts to a relay that has said this no more often than every 1.3 s, and always posts
  its last block of a slot when it can tell which that is. The other three get every round. So for most
  of a slot that relay holds a bid of ours that is up to a second or so older than the others'.
- **On the image of 19:15 to 23:48 UTC on the 26th.** This image decodes and checks the headers it is
  given once and not on every request. It turns a bid into a point on the curve with this project's
  arithmetic and no longer the third-party library's. A request took the guest less than half the time.
  - 1,368 slots went by and a bid was sent in 1,311, or 95.8%. Of the 57 without: in 24 no relay held
    a registration from the proposer, and 33 were built and nothing sent (next item).
  - 15,474 bids were sent, and every one was judged valid afterwards. No round ended after its slot
    began.
  - At the median there were twelve rounds a slot, a round took 0.52 s, and the last bid was 0.85 s
    before the slot.
  - Of 44,562 answers, 38,514 were 200 and 6,034 were 202. Five were 429. Five were 400: four for
    blocks on a parent or slot the relay had moved on from, and one "simulation failed: could not find
    parent block". Four posts had no answer.
- **Built and nothing sent, in 33 of those 1,368 slots.** Each of them had one round and no more. In
  nearly all of them the request was 10 MB or more and took the feeder 6 to 9 s to gather. The mempool
  that night held transactions, several at a time, that each read about 1,100 storage slots, alongside
  the kind that touches hundreds of accounts. The block from such a round either was empty (about a
  quarter of them) or was finished by the guest more than half a second after the time its request
  allowed, and the guest sends neither. The image before had no such slot because its hours had no
  such transactions: all 33 came after 20:40 UTC. (Some thirty more slots had an empty last round and
  an earlier bid that stood. That is under "What is not done".)

  Since 00:53 UTC on the 27th the feeder has a rule for this. A transaction's width is the number of
  accounts it touches plus a quarter of the storage slots it reads. 99 in 100 are narrower than 60 and
  are always proposed. The wider ones in a round are proposed while they fit what the round has time
  for, which in a head's first round is little.

  In 60 slots on our own machine, with the same transactions in the mempool, the rule held some back
  in twelve. Every slot had a block sent, and no first round took more than 2.2 s, where six of 40 had
  taken 4.4 to 5.4 s without it. At the relays since, up to 03:14 UTC on the 27th (705 slots), the only
  slots built for with nothing sent were the three that the feed began an hourly run in. The rule
  chooses by what a transaction costs to prove and not by who sent it, as does the feeder's rule of
  leaving out transactions that are slow to run (under "What is not done").
- **A bug in the engine, found on the 26th, was in every image before that of 23:53 on the 26th.**
  When a transaction is left out of a block because the proofs do not reach a storage slot it reads,
  the engine could keep that slot as an empty one. A later transaction in the same block that read it
  would then be run on a value the state does not have. The result would be an invalid block, with a
  bid on it. We know of no such block. Each one counted above as valid was judged by a node after it
  was built, and a relay that checks blocks would refuse one. It is fixed in the source and tested
  there (the [long threat model][long] has the full account), and the image that has been running
  since 23:53 UTC on the 26th has the fix.
- **Two hours on one image, looked at closely** (the third of the eight there have been; from 04:28 UTC
  on the 25th, 600 slots). 3,172 blocks were built and 3,102 sent. Of the 70 not sent, 42 were for
  proposers no relay had a registration from, 26 paid no more than one already sent for the slot, and
  two were too late. Of 9,934 answers, 7,024 were 200, 2,907 were 202 and three were none. None was a
  refusal.
- **Timing** in those two hours.
  - Two of the 3,102 bids had their round end after the slot began, by 0.6 s and 0.8 s. Both were in
    rounds in which one relay gave no answer in the time allowed.
  - The last bid of a slot was in 0.81 s before it at the median. There were five rounds a slot, and a
    round took 1.1 s at the median.
  - A slot's last round is its largest. At the median of each part, the feeder spent 0.35 s gathering
    transactions and proofs and 0.98 s asking the guest. Asking the guest is the request (2.2 MB by
    then) crossing the internet, the build, and the posts to the relays with their answers. Measured
    separately on an earlier image, those three took 0.15 s, 0.45 s and 0.07 s.
  - Since 12:28 on the 25th the feeder no longer waits between rounds. In the two hours from 12:48
    (600 slots) there were six rounds a slot at the median, and the last bid was 0.76 s before the
    slot.
- **The first hours were slower.** In the first hour, from 18:30 UTC on the 24th, 1,121 blocks were
  built and 1,088 sent, with four rounds a slot 1.6 s apart, and two bids were answered after their
  slot began. In the hour from 19:58, on the next image, 1,540 were built and 1,490 sent. Of 4,840
  answers, 3,344 were 200, 1,495 were 202 and one was none. No bid was answered after its slot began.
- **Until the image of 04:27 on the 25th, Google's host reset the TDX VM on about one request in eight
  for a quote** (17 of 130 on a test machine, three of fifteen on the running one).
  - Three times in six hours (22:58 and 23:58 UTC on the 24th, 01:59 on the 25th) the guest asked for
    a quote, the call never returned, and the VM was started afresh with nothing on its console.
  - Every start generates new keys. So for more than three hours that night its bids at the relays
    were under keys this repository did not name. The bidding went on, some slots later each time.
  - We found the cause by experiment. The firmware keeps a timer interrupt going every 10 ms, and the
    resets came when one fell due while the host was making the quote. We do not know why the host
    does that. A Linux guest, which does not run the firmware's timer, got 350 quotes out of 350.
  - That image stopped the timer for the call: 818 requests on Google's machines (768 on a test
    machine, 50 on the running one) and no reset. The images since stop it once, when they start. On
    the first two of them there were 505 requests (400 on a test machine, 105 on the running ones) and
    no reset.
  - Once in those, the connection for the next request was not made in the ten seconds allowed, with
    the guest still up and under the same key. That is not explained.
  - The feeder used to ask every hour. It now asks once for each start.
- **How a slot's last round came to nothing, image by image.** A slot's last round is started as late
  as will fit, after a wait.
  - On the image of 17:12 on the 25th, that round came to nothing in 143 of 3,096 slots from Google
    Cloud (17:13 UTC on 2026-11-25 to 03:31 on the 26th; 182 of 4,037 by 06:40). The round's request
    was two megabytes sent from the machine with the node, and it took so long to arrive (0.38 s at
    the median, where the round before took 0.12 s) that the time it allowed for transactions was
    gone. The block was empty, the guest held it back, and the slot's last bid was an earlier round's,
    3.1 s before the slot at the median.
  - By the sending machine's own TCP statistics, packets lost between it and the guest hold its
    sending window near 150 packets and now and then far lower, and such a request is 1,200 or more.
    Those requests were larger than they needed to be: each carried again nearly everything the one
    before it did.
  - The images since 15:19 on the 26th are sent only what they have not already been sent. In a trial
    on Google Cloud with no relay (300 slots each way, one hour after the other) the last round's
    request was 0.25 MB at the median where it had been 2.2, a round took 0.89 s where it had taken
    1.07, and the last round still came to nothing in 6 slots of 300 where it had in 10.
  - What was left had another cause. A round built its block from scratch, so a round with less time
    left than the previous round had used could not do as well. On the image of 19:15 on the 26th, 38
    of 1,368 slots at the relays had an empty last round.
  - The image of 26 November continues from the block before (under "What it does"). In 1,000
    slots on our own machine three had such a last round, one of them its only round. Those are the
    cases described under the numbers.
- **A full mempool, and one slow transaction: what happened.**
  - For three minutes on 2026-11-25 the feeder had 400 transactions to propose, which is the most it
    takes from its node's mempool. Rounds took 6 to 12 s where they normally take one, and on Google
    Cloud five slots in a row went by with nothing sent.
  - One call to the point-evaluation precompile cost the guest 3 s. That arithmetic, and BLS12-381's
    for the precompiled contracts, is still Jaune's on numbers of any size, and the guest looked at
    its clock between transactions and not inside one. The feeder now leaves such transactions out and
    gives a round no more than fits its time.
  - The image of 12:47 that day orders a full mempool's transactions less wastefully. Of four requests
    kept from those minutes, three were built in 55% to 70% of the time the image before took, and the
    fourth, the one with the point evaluation, in 86%.
  - The mempool filled again an hour and a half later and three times after. With the feeder's change
    every such slot had a bid, on Google Cloud (29 slots with 300 or more pending) and on our own
    machine (40), though in a third of the fullest there was only one bid, ready five seconds before
    the slot. (The feeder judged a second round by what the first had cost. It no longer does. In 40
    slots on our machine since, three of them full, every slot's last block was ready within 1.5 s of
    the slot.)
  - The images since 17:12 on the 25th have a limit of their own, so that this no longer depends on
    the feeder. A table says what each precompiled contract costs in time for its input, from
    measurements on the guest's runtime. A transaction in a block being built gets a quarter of a
    second of that time. A call that there is no time left for fails without being run, and the
    transaction is left out. With the feeder's filter off, the guest's longest round in 8,296 was
    1.38 s (below, under one machine).
  - What that leaves open: the table is an estimate, and for four BLS12-381 contracts it is a guess
    set above the measured ones. Work outside precompiled contracts is bounded by gas alone, which was
    not measured against time. A transaction that is left out costs its quarter second again every
    round, because the feeder is not told. And transactions that need those contracts for longer than
    that are still not built in at all.
- **No proposer took one of its blocks**, and none was expected to.

**On one machine** (Xeon Gold 6526Y, with the guest in TDX, the test relay beside it in place of the
relays, and reth's validator to judge each block). An image built to post to the test relay is a
different file from the one that posts to the real relays, with a different measurement. The code is
the same except for the list of relays and their certificate roots.

- 1,000 slots in a row on the code of the image that ran on Google Cloud until 12:47 UTC on the 25th,
  except for one later change to how a quote is asked for. Every slot had a block sent. 6,790 blocks
  were sent, and every one was judged valid by reth's validator and accepted by the test relay. None
  was late. There were seven rounds a slot, 0.75 s apart, with 0.35 s of the guest's work for each.
- 1,000 slots on the code after it (the firmware's timer stopped for good). 998 had a block sent, with
  6,627 blocks, all valid. The two slots without were in three minutes of a full mempool.
- 1,000 slots on the code that ran on Google Cloud from 12:47 to 17:05 on the 25th (it orders a full
  mempool faster), with the feeder's limit on what a round carries. 999 had a block sent. The one
  without was the first, which the run joined 1.3 s before it. 7,189 blocks were built and 7,039 sent,
  all valid, none late. There were eight rounds a slot at the median, with 0.33 s of the guest's work
  for each. The feeder had as many transactions as it will propose (400) in twelve of those slots, and
  every one had a block sent.
- On the code of the image that ran on Google Cloud from 17:12 on the 25th, with the feeder leaving no
  transaction out for being slow, so that the guest's own limit was what was tested.
  - There were 987 slots, for which the feeder asked 1,000 times (thirteen twice: at that time it took
    a slot for empty after four seconds, and the block came later).
  - 8,271 blocks were built and 8,133 sent, all valid, none late, with nine rounds a slot.
  - The guest's longest round was 1.38 s of 8,296, where a round with a slow transaction in it had
    taken as much as nine.
  - The mempool was full far more often than in any run before: 300 or more pending in 116 of the
    1,000, and all 400 in 67.
  - Two slots had no usable block, both because of the feeder's time and not the guest's. Once a proof
    was missing after 4.8 s of gathering and 0.3 s were left to fix it, and once the node had the new
    head nine seconds into its slot.
  - How many transactions the guest's limit left out is not counted. The guest does not say.
- The runs since: 1,000 slots on the image of 23:53 on the 26th, which is under the numbers with
  that image, and 1,000 on the image of 19:15 before it. For that one this report gives only
  that it had 14 rounds a slot (TODO.md has the rest).
- What "1,000 slots" means in the runs before the one on the image of 17:12: slots the builder was
  asked to build for. The feeder asked once for each new block of the chain, for the slot after it. In
  the run on the code of 12:47, 1,003 slots went by. The three not counted followed a slot whose
  proposer proposed nothing, and nothing was built for them.
- Before those, on the two images before them: 999 slots each (each run joined its first slot too
  late), with 7,017 and 6,415 blocks, all valid, none late.
- Three runs of 1,000 slots on earlier images: two with a block for every slot, one with 998.

[bn]: https://buildernet.org/blog/2025/04/28/buildernet-v1.3
[long]: https://github.com/posix4e/cluck/blob/54fffa1a0c5495dd11eb9cd72d6172de03e84e8f/THREAT_MODEL.md
[bn-now]: https://buildernet.org/docs
[bn16]: https://buildernet.org/blog/2025/12/02/buildernet-v1.6
[jaune]: https://github.com/skbaek/jaune
[image-runs]: https://github.com/posix4e/cluck/actions/workflows/image.yml

import Kernel.Net.Serve
import Kernel.Evidence

/-! # The smallest app: a machine that says hello

Send it a name and a newline on TCP port 5005 and it greets the name and says how many it has greeted
since it started. Send it `attest` and a word of your own and, in a trust domain, it answers with
evidence that a machine running this program said that count to that word (`Kernel/Evidence.lean`).

It is here to be copied. Everything the app is, is in this file: what it keeps (the count, and what
asking for evidence takes), what it keeps for one connection (the bytes of a line not yet finished),
and what it answers. The card, the addresses and the TCP are the OS's (`Kernel/Net/Serve.lean`), and
the app never sees them. -/

open Kernel

/-- The longest line it will hold. A connection that sends more without a newline is hung up on, so
that nobody can make the machine hold as much as they care to send. -/
def longest : Nat := 256

/-- What has come on a connection, as the whole lines in it and what is left over. -/
def lines (held : ByteArray) : Array ByteArray × ByteArray := Id.run do
  let mut whole := #[]
  let mut start := 0
  for i in [0:held.size] do
    if held.get! i == 10 then
      whole := whole.push (held.extract start i)
      start := i + 1
  return (whole, held.extract start held.size)

/-- The 64 bytes evidence is of: the asker's word, cut or filled with zeros to 32 bytes, and how many
have been greeted, as 32 bytes with the most significant first. -/
def said (word : ByteArray) (greeted : Nat) : ByteArray :=
  let word := word.extract 0 32
  word ++ ByteArray.mk (Array.replicate (32 - word.size) 0)
    ++ ByteArray.mk ((Array.range 32).map fun i => (greeted >>> (8 * (31 - i))).toUInt8)

/-- What a line that asks for evidence begins with. What follows it on the line is the asker's word. -/
def asking : ByteArray := "attest ".toUTF8

/-- The service. The bytes of a name go back as they came: nothing here takes them for text. -/
def hello : Service (Nat × Witness) ByteArray where
  fresh := .empty
  receive kept held bytes := do
    let (whole, rest) := lines (held ++ bytes)
    if rest.size > longest || whole.any (·.size > longest) then return (kept, none, .empty)
    let mut (greeted, witness) := kept
    let mut reply := ByteArray.empty
    for line in whole do
      if line.extract 0 asking.size == asking then
        let (kept, evidence) ← witness.evidence (said (line.extract asking.size line.size) greeted)
        witness := kept
        reply := reply ++ (evidence.line ++ "\n").toUTF8
      else
        greeted := greeted + 1
        reply := reply ++ "hello, ".toUTF8 ++ line ++ s!". That makes {greeted}.\n".toUTF8
    return ((greeted, witness), some rest, reply)

def main : IO UInt32 := Net.serve 5005 hello (0, {})

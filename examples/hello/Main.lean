import Kernel.Net.Serve

/-! # The smallest app: a machine that says hello

Send it a name and a newline on TCP port 5005 and it greets the name and says how many it has greeted
since it started. It is here to be copied. Everything the app is, is in this file: what it keeps
(`Nat`, the count), what it keeps for one connection (the bytes of a line not yet finished), and what
it answers. The card, the addresses and the TCP are the OS's (`Kernel/Net/Serve.lean`), and the app
never sees them. -/

open Kernel

/-- The longest name it will hold. A connection that sends more without a newline is hung up on, so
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

/-- The service. The bytes of a name go back as they came: nothing here takes them for text. -/
def hello : Service Nat ByteArray where
  fresh := .empty
  receive greeted held bytes := do
    let (names, rest) := lines (held ++ bytes)
    if rest.size > longest || names.any (·.size > longest) then return (greeted, none, .empty)
    let mut greeted := greeted
    let mut reply := ByteArray.empty
    for name in names do
      greeted := greeted + 1
      reply := reply ++ "hello, ".toUTF8 ++ name ++ s!". That makes {greeted}.\n".toUTF8
    return (greeted, some rest, reply)

def main : IO UInt32 := Net.serve 5005 hello 0

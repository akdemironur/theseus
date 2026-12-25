import Imported
import Theseus.Behavior

namespace App
open Theseus

abbrev Input := Int × Int

-- Six complete triples. Their third byte is always 0x80.
def inputs : List Input :=
  [(0xe0,0x80), (0xe1,0x80), (0xed,0xa0), (0xe1,0xa0), (0xe0,0xbf), (0xed,0x9f)]


-- RFC 3629, UTF8-3. Test the language independently of the C++ branch order.
def expected (x : Input) : Int :=
  let (a,b) := x
  if ((a = 0xe0 ∧ 0xa0 ≤ b ∧ b ≤ 0xbf) ∨
      (0xe1 ≤ a ∧ a ≤ 0xec ∧ 0x80 ≤ b ∧ b ≤ 0xbf) ∨
      (a = 0xed ∧ 0x80 ≤ b ∧ b ≤ 0x9f) ∨
      (0xee ≤ a ∧ a ≤ 0xef ∧ 0x80 ≤ b ∧ b ≤ 0xbf)) then 1 else 0

def start (x : Input) : State :=
  .live [.invoke ⟨.int,.prvalue,"accept"⟩ symbol [0,1]] [.num x.2,.num x.1] {}

def Claim (p : Program) : Prop :=
  ∀ x ∈ inputs, Behavior.MustReach p (start x) (.final (.normal (expected x)))
    (fun s t => RollbackTrace.observe s t = [])

end App

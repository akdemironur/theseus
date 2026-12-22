import Imported
import Theseus.Library.Direct
import Theseus.Library.Unique.Target
import Theseus.Library.Dynamic.Rules
import Theseus.Framework.Inspect

noncomputable section
namespace App
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def address : Option Nat → Addr
  | none => .null
  | some j => ⟨j, 0⟩

def dispose (m : Memory) : Option Nat → Memory
  | none => m
  | some j => Dynamic.released m j

/-- Two expired blocks, the synthetic receiver and the by-value pointer. -/
def afterCall (m : Memory) (q : Option Nat) := Method.padded (dispose m q) 2

/-- A read/write loan alone does not authorize delete. -/
def required (γ : GName) (x : Int) : Option Nat → Assertion
  | none => iprop(emp)
  | some j => iprop(owner γ j (.dynamic false) .int 1 ∗ slice γ ⟨j,0⟩ 0 [x])

def target := symbol

def Claim (p : Program) : Prop :=
  ∀ (m : Memory) (a : Addr) (b : Block) (q : Option Nat),
    Method.Direct m a b "Retirer" → b.phase = .live → Unique.Target m q →
    ∀ (i : Info) (order : List Nat) (args rest : Stack) (k : Code),
    gather order args = ([.ptr a, .ptr (address q)], rest) →
    Object.Ordinary k → m.blocks.size + 2 ≤ 2^31 →
    let start := State.live (.invoke i symbol order :: k) args m
    let out := afterCall m q
    To p start (.live k (.unit :: rest) out) ∧
    Method.Direct out a b "Retirer" ∧
    (∀ j, j < m.blocks.size → q ≠ some j → out.blocks[j]? = m.blocks[j]?) ∧
    (∀ j, q = some j → out.blocks[j]? = some none ∧
      out.load (.loc ⟨j,0⟩) = .error (.ub "object outside its lifetime")) ∧
    ∀ (γ : GName) (x : Int) (F : Assertion),
      Rule γ p start m iprop(required γ x q ∗ F) k rest
        (fun exit m' events => iprop(⌜exit = .value .unit ∧ m' = out ∧ events = []⌝ ∗ F))

end App

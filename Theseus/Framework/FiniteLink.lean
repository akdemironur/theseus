import Theseus.Framework.FiniteSequence
import Theseus.Logic.Normal

/-! Keep the linked roots separate from witness search. -/
namespace Theseus.Framework.Finite
open Logic

def Covers {S A : Type} (m : Model S A) (h : Program) : Prop :=
  (h.funcs.map Func.name).Nodup ∧ h.records = [] ∧
  (h.funcs.map Func.name).length = m.keys.length ∧
  ∀ key ∈ m.keys, refName key ∈ h.funcs.map Func.name

variable {S A : Type} {m : Model S A} {h p : Program} {answer : Int}

open Iris Iris.BI
local bi (IProp CppGF)

/-- The client can choose any legal finite sequence. The complete result
    trace and the original memory are visible at its continuation. -/
def Sequences (m : Model S A) (p : Program) : Prop :=
  ∀ (xs : List A), xs ⊆ m.actions → ∀ (γ : GName) (mem : Memory) (id : String)
    (a : Addr) (g : Nat), mem.lookup id = .ok (.loc a) → Canonical mem a m.raw →
    mem.blocks.size ≤ 2^31 → ∀ (i j : Info) (k : Code) (vs : Stack) (R : Assertion),
    Triple γ p (.live (calls id i j (m.program xs) ++ k) vs mem)
      mem iprop(point γ a g m.raw ∗ R) k (pushes (m.results xs) vs)
      (fun e out w => iprop((⌜e = .fall ∧ out = mem ∧ w = [] ∧ out.blocks.size ≤ 2^31⌝ ∗
        point γ a g m.raw) ∗ R))

structure Certified (m : Model S A) (h p : Program) (answer : Int) : Prop where
  allKeys : Covers m h
  linked : Header.Linked h p
  operations : Provider m p
  sequences : Sequences m p
  main : VerifiedMain p (· = answer) (fun _ => False)
  safe : NormalResult p answer

theorem Certified.link (full : Covers m h) (ln : Header.Linked h p)
    (library : ∀ {q : Program}, Header.Linked h q → Provider m q)
    (client : Interface m p → VerifiedMain p (· = answer) (fun _ => False)) :
    Certified m h p answer := by
  have provider := library ln
  have verified := client (Provider.expose provider)
  exact ⟨full,ln,provider,fun xs ok γ mem id =>
    Provider.owned (id := id) provider xs ok γ mem,verified,verified.normal⟩

theorem Certified.exactResult (c : Certified m h p answer)
    (witness : OutcomeOf p (.normal answer)) (o : Outcome) :
    OutcomeOf p o ↔ o = .normal answer :=
  ⟨c.main.only,fun eq => eq.symm ▸ witness⟩

macro "cpp_finite_link " lib:term:arg " with " client:term:arg : tactic =>
  `(tactic| exact Certified.link (by unfold Covers; decide +kernel)
      (by constructor <;> first | rfl | decide +kernel) @$lib $client)

end Theseus.Framework.Finite

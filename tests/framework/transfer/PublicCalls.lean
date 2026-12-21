import Theseus.Logic.Invocation
import Theseus.Logic.ReturnRules
import Theseus.Logic.Changes

/-! A contract-only client. The inner operation returns the argument of
the outer one. Either operation may run local lifetimes. Their public
effects retire all new slots and leave earlier caller storage unchanged. -/
noncomputable section
namespace PublicCalls
open Theseus Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Result where
  value : Int
  slots : Nat
  events : Nat → Word

def Result.post (r : Result) (m : Memory) : Ensures := fun e out w =>
  iprop(⌜e = .value (.num r.value) ∧ w = r.events m.blocks.size ∧
    Changes m out r.slots (fun _ => False)⌝)

def Contract (p : Program) (key : String) (x : Int) (r : Result) : Prop :=
  ∀ (m : Memory) γ k vs, m.constantFloor = none → m.blocks.size ≠ 0 →
    m.blocks.size + r.slots ≤ 2^31 → Object.Ordinary k →
    Invocation γ p key [.num x] m iprop(emp) k vs (r.post m)

def thenResult (a b : Result) : Result :=
  ⟨b.value,a.slots + b.slots,fun n => a.events n ++ b.events (n + a.slots)⟩

structure Site where
  inner : Info
  outer : Info
  argument : Info

def Site.expr (s : Site) (first second : String) (n : Int) : Expr :=
  .call s.outer second [.call s.inner first [.lit s.argument n]]

variable {p : Program} {first second : String} {n : Int} {a b : Result} {s : Site}
  {m : Memory} {γ : GName} {k : Code} {vs : Stack}

theorem nested (one : Contract p first n a) (two : Contract p second a.value b)
    (lit : literal s.argument n = .num n) (runtime : m.constantFloor = none)
    (nz : m.blocks.size ≠ 0) (room : m.blocks.size + (a.slots + b.slots) ≤ 2^31)
    (ordinary : Object.Ordinary k) :
    Rule γ p (.live (.eval (s.expr first second n) :: k) vs m) m iprop(emp) k vs
      ((thenResult a b).post m) := by
  intro w post frame next
  apply To.wp Arguments.call1
  apply To.wp Arguments.call1
  apply To.wp (Eval.lit _ _)
  rw [lit]
  have call := one m γ (.invoke s.outer second [0] :: k) vs runtime nz
    (by omega) (fun _ _ => ordinary _ _) s.inner [0] (.num n :: vs) rfl
  apply call w post frame
  intro e mid word
  dsimp only [Result.post]
  iintro ⟨W,%facts,F⟩
  obtain ⟨rfl,rfl,h⟩ := facts
  have size := h.size
  have outer := two mid γ k vs (h.runtime runtime) (by omega) (by omega)
    ordinary s.outer [0] (.num a.value :: vs) rfl
  simp only [resume]
  iapply outer (w ++ a.events m.blocks.size) post frame (fun ex out more => by
    dsimp only [Result.post]
    iintro ⟨W,%finish,F⟩
    obtain ⟨rfl,rfl,last⟩ := finish
    rw [List.append_assoc, size]
    iapply next (.value (.num b.value)) out
      (a.events m.blocks.size ++ b.events (m.blocks.size + a.slots)) $$ [$W $F]
    dsimp only [Result.post]
    ipureintro
    exact ⟨rfl,rfl,h.trans last⟩) $$ [$W $F]

#print axioms nested
end PublicCalls

import Accumulator
import Theseus.Framework.GuardedMode

/-! The original provider proves its two rules on the header. For the
    literal-prefix comparison check dispatch on any linked executable,
    using the guarded method rules and the provider's existing spatial
    update. There is no assumption about a main or its arguments. -/
noncomputable section
namespace Accumulator.Client.Single
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Framework Theseus.Library
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {s : Site} {n : Int}

theorem field (h : Ready m s n) :
    Located m cls s.loc .none valueDef.field.id s.field (s.storage m) 0 .int (.num n) :=
  ⟨ReceiverField.inside (member := ⟨valueDef.field.id,false,some s.field,0⟩)
    h.direct rfl rfl trivial,h.slot,by simp⟩

theorem stepRun (link : Header.Linked Pair.a p) (h : Ready m s n) (range : Bound n) :
    MethodRun (advanceDef.link link) s.loc .none m (after m s n) (response n) := by
  have slot := field h
  by_cases stop : n = 10
  · simp only [response,after,stop,↓reduceIte]
    subst n
    cpp_guard_invoke h.direct
    cpp_guard_run
  · simp only [response,after,stop,↓reduceIte]
    unfold increment
    have fits : Fits (n+1) := by unfold Bound at range; unfold Fits; omega
    cpp_guard_invoke h.direct
    apply Guarded.allow
    · exact methodBinary slot.read (methodLiteral (x := 10) rfl) rfl rfl rfl rfl rfl (methodNe stop)
    refine Guarded.last (slot.assign ?_) Eval.lit
    exact Eval.add rfl (fun _ _ => rfl) slot.read (methodLiteral (x := 1) rfl) fits

theorem getRun (link : Header.Linked Pair.a p) (h : Ready m s n) :
    MethodRun (getDef.link link) s.loc .none m (Method.padded m 1) (.num n) := by
  cpp_guard_invoke h.direct
  exact Guarded.ret (field h).read

theorem advanceRule (link : Header.Linked Pair.a p) : Advance p advanceDef.key concrete := by
  intro γ m s n i k vs support range ordinary room
  change Supports m s at support
  dsimp only [concrete]
  apply Rule.inspect support.read
  intro ready
  refine Rule.lift (exit := .value (response n)) (out := after m s n)
    (stepRun link ready range i k vs [0] (.ptr s.loc :: vs) rfl ordinary room) ?_
  dsimp only [result]
  iintro H
  imod update γ ready $$ H with ⟨W,X⟩
  imodintro
  iframe W X
  ipureintro
  exact ⟨rfl,rfl,next_bound range,
    support.preserve (changed ready) (fun bad => Nat.ne_of_lt support.before bad.2),changed ready⟩

theorem getRule (link : Header.Linked Pair.a p) : Get p getDef.key concrete := by
  intro γ m s n i k vs support range ordinary room
  change Supports m s at support
  dsimp only [concrete]
  apply Rule.inspect support.read
  intro ready
  refine Rule.lift (exit := .value (.num n)) (out := Method.padded m 1)
    (getRun link ready i k vs [0] (.ptr s.loc :: vs) rfl ordinary room) ?_
  dsimp only [result]
  iintro ⟨W,X⟩
  imodintro
  iframe X
  isplitl [W]
  · iapply heap.transport (out := Method.padded m 1) _ ready.direct.runtime $$ W
    intro _ _ hb
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb
  ipureintro
  have kept := Changes.holes m 1 (fun _ => False)
  exact ⟨rfl,rfl,range,support.preserve kept id,kept⟩

theorem spec (link : Header.Linked Pair.a p) : Spec p advanceDef.key getDef.key concrete :=
  ⟨advanceRule link,getRule link⟩

#print axioms stepRun
#print axioms getRun
#print axioms spec
end Accumulator.Client.Single

import ResetPrefix
import WideCall

/-! The edited destructor keeps its entry and normal return. Only its body
    changes. These paths end at the original continuation, with the same
    charges as their respective layouts. -/
namespace OwnerReset.Idle
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed
open OwnerDestroy (dropB)

def action : Func :=
  ⟨dropB.call.key,[⟨"this",.ptr (.record dropB.owner),false⟩],.void,.seq [.block []],true⟩

def Selected (p : Program) := p.funcs.find? (·.name == dropB.call.key) = some action

variable {p : Program} {m : Memory} {q : Unique.Point} {vs : Stack} {k : Code} {j : Nat}

/-- Execute an empty body, leave its frame and dispatch the member cleanup. -/
theorem emptyBody (m : Memory) (a : Addr) :
    To p (.live (.exec action.body :: .endCall dropB.call.key .void :: .barrier ::
        .drop :: .destroyMembers (.loc a) :: .barrier :: k) vs
        (Method.frame dropB.owner a .none m))
      (.live (.destroyMembers (.loc a) :: .barrier :: k) vs (Method.padded m 1)) := by
  refine Arguments.seq.trans (Arguments.block.trans ((To.leave rfl).trans ?_))
  refine To.step (u := .live (.leave :: .barrier :: .drop ::
    .destroyMembers (.loc a) :: .barrier :: k) (.unit :: vs)
    (Method.frame dropB.owner a .none m)) rfl rfl ?_
  exact Method.leave.trans (To.step rfl rfl (Segment.one rfl rfl))

theorem resume (m : Memory) (s : Unique.Site) (arg : String) (n : Nat) (rest : List Stmt) :
    To p (.live (.jump .ret :: suffix rest k) (.unit :: vs)
        (Method.padded (Method.body dropB.owner s.loc (.pointer arg .null) m) n))
      (.live k (.unit :: vs) (Method.padded m (n+2))) := by
  let home := Method.padded (Method.frame dropB.owner s.loc (.pointer arg .null) m) n
  refine (skipRest rest home).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs) home) rfl rfl ?_
  have empty : home.actions = [] := by
    have none : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [home,Memory.actions,Method.padded,Method.frame,Method.scope,none]
  refine (To.leave empty).trans ?_
  rw [show home.leave = Method.padded m (n+2) from releaseFrame m s n]
  exact Segment.one rfl rfl

theorem live {before after : Memory} (h : Unique.Target before (some j))
    (same : after.blocks[j]? = before.blocks[j]?) (n : Nat) :
    Unique.Target (Method.padded after n) (some j) ∧
    (Method.padded after n).blocks[j]? ≠ some none := by
  have copy := h
  obtain ⟨b,a,_⟩ := copy
  have found := same.trans a.present
  have keep := Object.holes_at (Array.getElem?_eq_some_iff.mp found).choose n
  refine ⟨Unique.Target.transport h ?_,?_⟩
  · rintro j' eq _
    cases eq
    exact keep.trans same
  · intro bad
    have contra := bad.symm.trans (keep.trans found)
    cases contra

#print axioms emptyBody
#print axioms resume
#print axioms live
end OwnerReset.Idle

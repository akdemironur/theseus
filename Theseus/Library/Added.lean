import Theseus.Library.MethodExit

/-! Account for every new block across calls that publish allocations.
The former retired slots remain dead. Newly occupied blocks must be
named by the published footprint. -/
namespace Theseus.Library
open Logic Logic.Indexed

structure Added (m out : Memory) (cost : Nat) (writes live : Nat → Prop) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + cost
  dead : ∀ j : Nat, m.blocks[j]? = some none → out.blocks[j]? = some none
  same : ∀ j, j < m.blocks.size → ¬writes j → out.blocks[j]? = m.blocks[j]?
  holes : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → ¬live j → out.blocks[j]? = some none

namespace Added
variable {m out mid : Memory} {d e : Nat} {W V A B L : Nat → Prop}

theorem changes (h : Changes m out d W) : Added m out d W A :=
  ⟨h.scopes,h.size,h.dead,h.same,fun j lo hi _ => h.retired j lo hi⟩

theorem trans (h : Added m mid d W A) (next : Added mid out e V B)
    (write : ∀ j, j < m.blocks.size → V j → W j) (keep : ∀ j, A j → L j) (add : ∀ j, B j → L j) :
    Added m out (d+e) W L := by
  have size := h.size
  refine ⟨next.scopes.trans h.scopes,by rw [next.size,size,Nat.add_assoc],fun j a =>
    next.dead j (h.dead j a),?_,?_⟩
  · intro j lt nw
    exact (next.same _ (by omega) (fun v => nw (write j lt v))).trans (h.same _ lt nw)
  · intro j lo hi none
    rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
    · exact next.dead _ (h.holes _ lo lt (fun a => none (keep j a)))
    · exact next.holes _ ge hi (fun b => none (add j b))

theorem after (h : Added m mid d W A) (next : Changes mid out e V)
    (write : ∀ j, V j → W j) : Added m out (d+e) W A :=
  h.trans (changes (A := A) next) (fun j _ => write j) (fun _ a => a) (fun _ a => a)

theorem widen (h : Added m out d W A) (incl : ∀ j, W j → V j) : Added m out d V A :=
  {h with same := fun j lt nv => h.same j lt (fun w => nv (incl j w))}

theorem restore {cls : String} {a : Addr} {arg : Method.Arg}
    (h : Added (Method.body cls a arg m) out d W A)
    (one : arg.cost = 1) (outside : ¬W m.blocks.size) :
    Method.Returning m out cls a arg ∧ Added m (Method.restored m out) (d+1) W A := by
  have sz : (Method.body cls a arg m).blocks.size = m.blocks.size + 1 := by
    cases arg <;> cases one <;> simp [Method.body,Method.frame,Memory.enter,Method.Arg.attach]
  have size := h.size
  rw [sz] at size
  have old (j : Nat) (lt : j < m.blocks.size) :
      (Method.restored m out).blocks[j]? = out.blocks[j]? := by
    simp [Method.restored,Nat.ne_of_gt lt]
  refine ⟨⟨h.scopes,one,?_⟩,rfl,by simp [Method.restored,size];omega,?_,?_,?_⟩
  · rw [h.same _ (by rw [sz];omega) outside]
    cases arg <;> cases one <;> simp [Method.body,Memory.enter,Method.frame,Method.Arg.attach]
  · intro j dead
    have lt := (Array.getElem?_eq_some_iff.mp dead).choose
    exact (old _ lt).trans (h.dead _ ((Method.prior lt).trans dead))
  · intro j lt nw
    exact (old _ lt).trans ((h.same _ (by rw [sz];omega) nw).trans (Method.prior lt))
  · intro j lo hi no
    simp only [Method.restored,Array.size_setIfInBounds] at hi
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · subst j; simp [Method.restored,show m.blocks.size < out.blocks.size by omega]
    · simp only [Method.restored,Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt lt)]
      exact h.holes j (by rw [sz];omega) hi no

end Added

end Theseus.Library

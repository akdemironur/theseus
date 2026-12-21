import JoinIteratorControls

/-! The stored pointer is a separate caller resource. Its bytes survive
    both paths. Its authority to designate the previous item does not. -/
noncomputable section
namespace IteratorJoin
open Theseus Framework Logic Logic.Indexed Library Library.Mini Iris Iris.BI
local bi (IProp CppGF)

variable {c : Caller.Views} {p : Program} {a : Input} {k : Code} {vs : Stack}
    {mid out : Memory} {γ : GName} {tag : Bool} {r : Result} {e : Exit} {w : Word}
    {ptr : Caller.Saved} {name : String} {i : Nat} {x : Item}

structure Saved (a : Input) (ptr : Caller.Saved) (name : String) (i : Nat) (x : Item) : Prop where
  points : ptr.pointer = x.loc
  borrowed : a.q.Borrow i x
  separate : ¬a.q.touches a.s ptr.index
  slot : a.m.blocks[ptr.index]? = some (some (ptr.block name))

theorem Observed.sameSlot (h : Observed c a tag r mid out e w)
    (ptrOK : Saved a ptr name i x) :
    out.blocks[ptr.index]? = some (some (ptr.block name)) := by
  have lt := (Array.getElem?_eq_some_iff.mp ptrOK.slot).choose
  have prior : mid.blocks[ptr.index]? = a.m.blocks[ptr.index]? := by
    cases h.cut.effect with
    | kept _ same =>
      rw [same]
      exact Object.holes_at lt 2
    | published _ _ _ _ change => exact change.effect.same _ lt ptrOK.separate
  have charge := h.charge
  exact (h.observer.same _ (by omega) id).trans (prior.trans ptrOK.slot)

def savedResult (c : Caller.Views) (γ : GName) (a : Input) (ptr : Caller.Saved)
    (name : String) (i : Nat) (x : Item) : Ensures := fun e out w =>
  iprop(∃ tag : Bool, ∃ r : Result, ∃ mid : Memory,
    ⌜Observed c a tag r mid out e w ∧ ptr.pointer = x.loc ∧
       out.blocks[ptr.index]? = some (some (ptr.block name)) ∧
       ((tag = false ∧ r.q.Borrow i x) ∨
        (tag = true ∧ out.blocks[x.root]? = some none ∧ ¬Projection out x))⌝ ∗
    usingPlan c.v c.pv γ a.s r.q r.b ∗ ptr.rights γ)

/-- Frame the saved slot through both calls and preserve the alternative
    needed by the next client operation. -/
theorem withSaved (spec : Caller.Spec p c) (h : Assumptions c a k)
    (ptrOK : Saved a ptr name i x) :
    Rule γ p (input a k vs) a.m iprop(own c γ a ∗ ptr.rights γ) k vs
      (savedResult c γ a ptr name i x) := by
  have call := (joined (γ:=γ) (vs:=vs) spec h).frame (ptr.rights γ)
  refine call.consequence (by iintro H;iexact H) ?_
  intro e out w
  unfold result savedResult
  iintro ⟨⟨%tag,%r,%mid,%seen,A⟩,P⟩
  iexists tag,r,mid
  iframe
  ipureintro
  refine ⟨seen,ptrOK.points,seen.sameSlot ptrOK,?_⟩
  cases tag
  · exact .inl ⟨rfl,(seen.preserved (γ:=γ) ptrOK.borrowed).1⟩
  · exact .inr ⟨rfl,(seen.expired ptrOK.borrowed).2,seen.noDereference ptrOK.borrowed⟩

#print axioms withSaved
end IteratorJoin

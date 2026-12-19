import Theseus.Applications.CircularExit

/-! Client-side installation of the generic eventful expression rules.
    Slots for saved scalars are inferred from the accumulated allocation
    cost. These slots never appear in user specifications. -/
noncomputable section
namespace Theseus.Applications.Circular
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
local bi (IProp CppGF)

def names (u o t : String) (j : Nat) := [(t,Addr.mk j 0),(o,⟨2,0⟩),(u,⟨1,0⟩)]
def scopes (u o t : String) (j : Nat) : List Scope :=
  [{names := names u o t j,owned := [j,2,1],exits := [("",.loc ⟨2,0⟩)]},{}]

structure Saved (u o t : String) (n j : Nat) (m : Memory) : Prop where
  listing : m.scopes = scopes u o t j
  first : Scalar j m
  covers : Covers u o n [j] m

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {u o t l q : String} {n j cost budget : Nat} {m out : Memory} {γ : GName}
  {xs ys : List Int} {x answer : Int} {ss : List Stmt} {W : Nat → Prop}

theorem Saved.after (saved : Saved u o t n j m) (step : Changes m out cost W) : Saved u o t n j out :=
  ⟨step.scopes.trans saved.listing,saved.first.after step,saved.covers.after step⟩

structure Slot where
  id : String
  index : Nat
  value : Int

def locals (u o : String) (n : Nat) : Option Slot → Memory → Prop
  | none => Base u o n
  | some s => Saved u o s.id n s.index

def frame (n : Nat) (γ : GName) : Option Slot → Assertion
  | none => owner γ 1 .auto .int n
  | some s => iprop(owner γ 1 .auto .int n ∗ ownedInt γ s.index s.value)

structure Ready (V : View) (A : Attachment) (u o : String) (n : Nat) (m : Memory) : Prop where
  held : A.held (fresh u o n) m
  live : V.live (fresh u o n).site n m
  name : m.lookup o = .ok (.loc (fresh u o n).site.loc)

theorem Ready.after (r : Ready V A u o n m)
    (active : V.live (fresh u o n).site n out) (step : Changes m out cost W) :
    Ready V A u o n out := by
  refine ⟨A.changed r.held step,active,?_⟩
  simpa only [Memory.lookup,step.scopes] using r.name

def focus (V : View) (A : Attachment) (u o : String) (n : Nat) :
    Dialogue.Protocol (List Int) (Option Slot) where
  ready := Ready V A u o n
  own := V.own (fresh u o n).site n
  context := locals u o n
  keep := frame n
  after := by
    rintro (_|s) m out cost h step
    · exact ⟨step.scopes.trans (Base.scopes h), fun j b hb =>
        ((Base.cover h).after step j b hb).resolve_left (by simp)⟩
    · exact Saved.after h step

end Theseus.Applications.Circular

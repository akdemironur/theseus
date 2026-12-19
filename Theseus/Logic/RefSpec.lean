import Theseus.Logic.RefBody
import Theseus.Logic.Linking

noncomputable section
namespace Theseus.Logic
open Iris Iris.BI
local bi (IProp CppGF)

/-- Global, non-overloaded int f(int&) on this ABI. The lookup premise
below checks the result against the import including its exception spec. -/
def refName (name : String) : String :=
  "_Z" ++ toString name.utf8ByteSize ++ name ++ "Ri"

def refPost (γ : GName) (a : Addr) (g : Nat) (m : Memory) (n z r : Int) :
    Ensures := fun e out v => iprop(
  ⌜e = .value (.num r) ∧ (∃ b, HasInt m a b n ∧ out = putInt m a b z) ∧ v = []⌝ ∗
  point γ a g z)

/-- At an admissible reference call, consume one live integer and give
it back at the same generation with value z. The result r can differ. -/
def RefSpec (p : Program) (name : String) (n z r : Int) : Prop :=
  ∀ γ i k vs m a g, Canonical m a n →
    Call γ p i (refName name) [0] (.loc a :: vs) m (point γ a g n) k vs
      (refPost γ a g m n z r)

macro "cpp_ref " p:term:arg name:str " [" n:term " ↦ " z:term "]" " returns " r:term : term =>
  `(RefSpec $p $name $n $z $r)

macro "cpp_point " γ:term:arg a:term:arg g:term:arg " ↦ " n:term : term =>
  `(point $γ $a $g $n)

variable {p : Program} {name id : String} {n z r : Int} {ss : List Stmt}

theorem RefSpec.frame (spec : RefSpec p name n z r) (γ : GName) (i : Info)
    (k : Code) (vs : Stack) (m : Memory) (a : Addr) (g : Nat) (hc : Canonical m a n)
    (R : Assertion) :
    Call γ p i (refName name) [0] (.loc a :: vs) m iprop(point γ a g n ∗ R) k vs
      (fun e out v => iprop(refPost γ a g m n z r e out v ∗ R)) := by
  cpp_frame (spec γ i k vs m a g hc) with R

/-- Execute the entire reference call including its return and both scope exits.
The segment can be used with either scalar or indexed permissions. -/
theorem Source.Body.invoke (body : Source.Body p id n ss z r)
    (lookup : p.funcs.find? (·.name == refName name) =
      some ⟨refName name,[⟨id,.int,true⟩],.int,.block ss,false⟩)
    (free : id ≠ "this") (direct : isVirtual (refName name) = false)
    {m : Memory} {a : Addr} {b : Block} (h : HasInt m a b n) (canon : Canonical m a n)
    (i : Info) (k : Code) (vs : Stack) :
    To p (.live (.invoke i (refName name) [0] :: k) (.loc a :: vs) m)
      (.live k (.num r :: vs) (putInt m a b z)) := by
  let u : Source.Slot id := ⟨(bindRef m id a).enter, a, b, n, lookup_ref _ _ _,
    h.bindRef id, canon b h⟩
  have steps := body u (.leave :: .endCall (refName name) .int :: k) vs
  rw [show u.atValue n = u.mem from u.current] at steps
  refine To.compose (ref_entry lookup free direct h i k vs) ?_
  refine To.compose Arguments.block (To.compose steps ?_)
  refine To.compose (Arguments.jumpScope rfl) ?_
  refine To.step (u := .live (.leave :: k) (.num r :: vs) (bindRef (putInt m a b z) id a)) rfl rfl ?_
  exact To.leave (m := bindRef (putInt m a b z) id a) rfl

theorem RefSpec.prove
    (lookup : p.funcs.find? (·.name == refName name) =
      some ⟨refName name,[⟨id,.int,true⟩],.int,.block ss,false⟩)
    (free : id ≠ "this") (direct : isVirtual (refName name) = false)
    (body : Source.Body p id n ss z r) : RefSpec p name n z r := by
  intro γ i k vs m a g canon
  apply Triple.inspect (agreement γ m a g n)
  rintro ⟨b,h,rfl⟩
  refine Triple.lift (e := .value (.num r)) (m' := putInt m a b z) (v := []) ?_ ?_
  · exact body.invoke lookup free direct h canon i k vs
  · unfold refPost
    iintro H
    imod write_point h z $$ H with ⟨W,X⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,⟨b,h,rfl⟩,rfl⟩

end Theseus.Logic

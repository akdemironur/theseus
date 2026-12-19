import Theseus.Library.Ring.Reached
import Theseus.Library.Ring.Links

/-! Two applications of the opaque overwrite rule at reachable
invocation sites. The interpreter prefix only establishes the sites
and the input tickets. The invocation proof covers every ordering.
The remaining client continuation is a premise. -/
noncomputable section
namespace Theseus.Library.Ring.Reached
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

def Applied (p : Program) (form : Overload) (n : Nat) (xs : List Int)
    (x : Int) (ys : List Int) : Prop :=
  ∃ st, Reaches p .all (initial p) st ∧ ∃ (s : Site) (m : Memory) (d : Addr) (i : Info) (k : Code),
    st = .live (.invoke i form.name [0,1] :: k) [.loc d,.ptr s.loc] m ∧
    Live s n m ∧ s.outside d ∧
    ∀ γ w post, (∀ out, Live s n out → Changes m out (pushCost n xs) (pushWrites s n xs) →
      heap γ out ∗ representation s n γ ys ∗ integer γ d 0 x ∗ owner γ s.base.block .auto .int n ⊢
        wp p (.live k [.unit] out) (w ++ pushEvents m n xs) post) →
      heap γ {} ⊢ wp p st w post

theorem applied {p : Program} {form : Overload} {q : Buffer Int} {x : Int}
    {xs : List Int} {depth : Nat} (link : Header.Linked library p)
    (rep : Represents q q.capacity xs)
    (found : (call? form q x (advanceState p depth (initial p))).isSome) :
    Applied p form q.capacity xs x (Model.window q.capacity xs x) := by
  let call := (call? form q x (advanceState p depth (initial p))).get found
  refine ⟨_,path p depth _,call.site,call.m,call.d,call.i,call.k,call.invoked,
    call.live,call.outside,?_⟩
  exact fun _ _ _ next => call.verify link rep next

private def three : Buffer Int := ⟨[10,20,30],3,0,3⟩
private def four : Buffer Int := ⟨[5,2,3,4],4,1,4⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem window_push : Applied window .rvalue 3 [10,20,30] 40 [20,30,40] := by
  refine applied (q := three) (xs := [10,20,30]) (x := 40) (depth := 921) linkWindow ?_ ?_
  · exact Represents.pack [10,20,30] [] (by decide)
  · decide +kernel

theorem weighted_push : Applied weighted .lvalue 4 [2,3,4,5] 6 [3,4,5,6] := by
  refine applied (q := four) (xs := [2,3,4,5]) (x := 6) (depth := 1512) linkWeighted ?_ ?_
  · refine ⟨rfl,rfl,by decide,rfl,by decide,?_⟩
    intro i hi
    change i < 4 at hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> rfl
  · decide +kernel

/-- A guessed argument value cannot be used to obtain the input
ticket at the same reached invocation. -/
theorem reject_wrong_argument :
    (call? .rvalue three 41 (advanceState window 921 (initial window))).isSome = false := by
  decide +kernel

end Theseus.Library.Ring.Reached

import Theseus.Logic.SliceExchange
import Theseus.Library.Queue.Calls
import Theseus.Library.Queue.Mutation

/-! Lift the imported invocations into the hidden representation. Each
proof is uniform in the program linked against the shared header. -/
noncomputable section
namespace Theseus.Library.Queue
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {s : Site} {g n : Nat} {xs : List Int} {γ : GName}
  {m out : Memory} {q : Buffer Int} {state : State} {k : Code} {vs : Stack}
  {P : Assertion} {Q : Ensures} {v : Value} {cost : Nat} {writes : Nat → Prop}

private def resources (s : Site) (g : Nat) (γ : GName) (q : Buffer Int) (P : Assertion) :=
  iprop(fields γ s q ∗ slice γ s.base g q.cells ∗ storage γ s ∗ P)

private theorem expose (live : Live s n m)
    (prove : ∀ q, Represents q n xs → Ready m s q →
      Certified γ p state m (resources s g γ q P) k vs Q) :
    Certified γ p state m iprop(representation s g n γ xs ∗ P) k vs Q := by
  intro A finish
  unfold representation
  iintro ⟨W,⟨%q,%rep,H,A,S⟩,B⟩
  ihave %ready := fields.ready live.layout $$ [$W $H]
  iapply prove q rep ready A finish
  unfold resources
  iframe

private theorem conclude {X : GName → Assertion} {q' : Buffer Int} {ys : List Int}
    (path : To p state (.live k (v :: vs) out))
    (live : Live s n out) (step : Changes m out cost writes) (rep : Represents q' n ys)
    (update : heap γ m ∗ resources s g γ q P ⊢ |==>
      (heap γ out ∗ resources s g γ q' (X γ))) :
    Certified γ p state m (resources s g γ q P) k vs
      ((concrete.obj s g n).result γ m ys v cost writes X) := by
  refine Certified.lift (out := out) (e := .value v) path ?_
  dsimp only [Indexed.View.result,View.obj,concrete,representation]
  unfold resources at *
  iintro H
  imod update $$ H with ⟨W,H,A,S,B⟩
  imodintro
  iframe W B
  isplitr
  · ipureintro; exact ⟨rfl,rfl,live,step⟩
  iexists q'
  iframe
  ipureintro
  exact rep

private theorem unchanged {X : GName → Assertion} (live : Live s n m)
    (rep : Represents q n xs) (path : To p state (.live k (v :: vs) (retired m cost))) :
    Certified γ p state m (resources s g γ q (X γ)) k vs
      ((concrete.obj s g n).result γ m xs v cost writes X) := by
  have keep := Changes.holes m cost (fun _ => False)
  refine conclude path (live.frame keep (by simp)) (Changes.holes m cost writes) rep ?_
  iintro ⟨W,H⟩
  imodintro
  iframe H
  iapply heap_retired live.range.runtime cost $$ W

theorem size_certified (link : Header.Linked library p) : SizeWith Certified p concrete := by
  intro s g n xs γ i k vs m order stack hd phase live room
  change Live s n m at live
  refine expose (xs := xs) live ?_
  intro q rep ready
  exact unchanged live rep (size link ready rep hd phase room)

theorem push_certified (link : Header.Linked library p) : PushWith Certified p concrete := by
  intro s g n xs x _ γ i k vs m order stack hd phase live room
  change Live s n m at live
  refine expose (xs := xs) live ?_
  intro q rep ready
  by_cases available : xs.length < n
  · obtain ⟨b,hb,_,el,_⟩ := live.range.allocated
    have idx := (rep.push_arithmetic live.limit available).2.2.1
    have read := List.getElem?_eq_getElem idx
    let y := q.cells[slot q.capacity q.head q.count]
    simp only [pushes,available,↓reduceIte]
    apply Certified.inspect (φ := Slot m (s.cell (slot q.capacity q.head q.count)) b g .int .live (.num y))
    · unfold resources
      iintro ⟨W,-,A,-⟩
      ihave %cell := slice.atBlock read hb $$ [$W $A]
      ipureintro
      exact cell
    intro target
    have step := push_changes ready available target x
    have valid : Live s n (pushAfter m s q b x) :=
      ⟨(ready.pushed b x).layout,step.range live.range,live.limit⟩
    refine conclude (push_success link ready rep live.limit available target el hd phase room)
      valid step (rep.append available x) ?_
    unfold resources
    iintro ⟨W,H,A,S,B⟩
    imod push_update ready read target x $$ [$W $H $A] with ⟨W,H,A⟩
    imodintro
    iframe
  · have full := Nat.le_antisymm rep.bound (Nat.le_of_not_gt available)
    simp only [pushes,available,↓reduceIte]
    exact unchanged live rep (push_full link ready rep full hd phase room)

theorem pop_certified (link : Header.Linked library p) : PopWith Certified p concrete := by
  intro s g n xs a h old outside γ i k vs m order stack hd phase live room
  change Live s n m at live
  refine expose (xs := xs) live ?_
  intro q rep ready
  apply Certified.inspect (φ := ∃ c, Slot m a c h .int .live (.num old))
  · unfold resources output integer
    iintro ⟨W,-,-,-,B⟩
    iapply Indexed.agreement $$ [$W $B]
  rintro ⟨c,target⟩
  cases xs with
  | nil => exact unchanged live rep (pop_empty link ready rep target hd phase room)
  | cons x xs =>
    obtain ⟨b,hb,_,el,_⟩ := live.range.allocated
    apply Certified.inspect (φ := Slot m (s.cell q.head) b g .int .live (.num x))
    · unfold resources
      iintro ⟨W,-,A,-⟩
      ihave %cell := slice.atBlock rep.front hb $$ [$W $A]
      ipureintro
      exact cell
    intro source
    have step := pop_changes ready target outside x xs
    have valid : Live s n (popAfter m s q a c x) :=
      ⟨(ready.popped outside c x).layout,step.range live.range,live.limit⟩
    refine conclude (pop_success link ready rep live.limit source el target outside hd phase room)
      valid step rep.advance ?_
    dsimp only [resources,popped,List.headD]
    rw [show q.advance.cells = q.cells by rfl]
    iintro ⟨W,H,A,S,B⟩
    imod pop_update ready target outside x $$ [$W $H $B] with ⟨W,H,B⟩
    imodintro
    iframe

theorem size_spec (link : Header.Linked library p) : Size p concrete :=
  fun s g n xs => (size_certified link s g n xs).rule

theorem push_spec (link : Header.Linked library p) : Push p concrete :=
  fun s g n xs x fits => (push_certified link s g n xs x fits).rule

theorem pop_spec (link : Header.Linked library p) : Pop p concrete :=
  fun s g n xs a h old outside => (pop_certified link s g n xs a h old outside).rule

end Theseus.Library.Queue

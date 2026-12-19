import Theseus.Library.Mini.GrowAPI

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

variable {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {x : Item} {j n : Nat}
  {v : Mini.View} {pv : PlanView} {p : Program} {borrow : Append.SourceView}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  {w : Word} {Φ : Post} {γ : GName} {R : Assertion}
  (spec : Grow.Spec p v pv borrow) (live : v.live s q m) (plan : pv.live q.plan m)
  (legal : b.Legal) (guarded : m.blocks[0]? = some none) (view : q.Borrow j x)
  (le : n ≤ limit) (space : q.size+1 ≤ n) (ordinary : Object.Ordinary k)
  (safe : ∀ a, escapesCleanup (Catch.object a) k = false)
  (room : m.blocks.size+9*q.size+24 ≤ 2^31)
  (hd : gather order stack = ([.ptr s.loc,.num n,.ptr x.loc],vs))
  (ok : b.allocations ≠ 0)

include spec live plan legal guarded view le space ordinary safe room hd ok

-- After successful growth, the appended value is readable through
-- the new sequence. The previous item identity is no longer valid.
example (yes : Grow.Enough (b.spend .allocation) (q.size+1))
    (next : ∀ out (u : Mini.State) paid, v.live s u out → u.contents = q.contents ++ [x.value] →
      (∀ a, ¬u.Borrow a x) → heap γ out ∗ usingPlan v pv γ s u (counted paid q.items) ∗ R ⊢
        wp p (.live k (.unit :: vs) out) (w ++ Grow.completedEvents m q.items) Φ) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢
      wp p (.live (.invoke i growName order :: k) stack m) w Φ := by
  refine spec (last := some x) live plan legal guarded (.inl ⟨j,view⟩)
    (by omega : 0 < n) le space ordinary safe room i order stack hd w Φ R ?_
  intro e out word
  have enough : Grow.Enough (b.spend .allocation) (Grow.count q (some x)) := yes
  rw [Grow.post,ite_eq_right ok,ite_eq_left enough]
  unfold Grow.completed
  rw [show Method.padded m 0 = m from rfl]
  iintro ⟨H,⟨%u,%paid,%facts,U⟩,F⟩
  obtain ⟨rfl,rfl,_,_,_,values,_,step,active,_⟩ := facts
  simp only [resume]
  iapply next out u paid active values (step.invalidates view) $$ [$H $U $F]

-- Any refused copy returns the original borrow and the exception.
example (no : ¬Grow.Enough (b.spend .allocation) (q.size+1))
    (next : ∀ out (r : Grow.Refusal), Projection out x →
      Copy.Refused r.paid r.cost r.code r.final →
      heap γ out ∗ usingPlan v pv γ s q r.budget ∗ Catch.rights γ (r.site m 0) r.code ∗ R ⊢
        wp p (.live (.propagate (Catch.object (r.site m 0)) :: k) vs out)
          (w ++ Grow.events m r.partialState.items) Φ) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢
      wp p (.live (.invoke i growName order :: k) stack m) w Φ := by
  refine spec (last := some x) live plan legal guarded (.inl ⟨j,view⟩)
    (by omega : 0 < n) le space ordinary safe room i order stack hd w Φ R ?_
  intro e out word
  have insufficient : ¬Grow.Enough (b.spend .allocation) (Grow.count q (some x)) := no
  rw [Grow.post,ite_eq_right ok,ite_eq_right insufficient]
  unfold Grow.refusedCopy usingPlan
  rw [show Method.padded m 0 = m from rfl]
  iintro ⟨H,⟨%r,%facts,⟨V,B⟩,E⟩,F⟩
  obtain ⟨rfl,rfl,_,_,_,_,refused,_,_,valid,_⟩ := facts
  ihave %access := v.inspect valid view $$ [$H $V]
  simp only [resume]
  unfold usingPlan at next
  iapply next out r access refused $$ [$H $V $B $E $F]

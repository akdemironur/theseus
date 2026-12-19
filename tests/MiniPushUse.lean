import Theseus.Library.Mini.PushAPI

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

variable {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {x : Item} {j : Nat}
  {v : Mini.View} {pv : PlanView} {p : Program} {borrow : Append.SourceView}
  {k : Code} {vs : Stack} {i : Info} {self arg : Expr}
  {w : Word} {Φ : Post} {γ : GName} {R : Assertion}

-- Pushing a borrow into the same non-full vector preserves that borrow
-- and gives the new element the same value and a fresh identity.
example (spec : Push.Spec p v pv borrow) (live : v.live s q m) (plan : pv.live q.plan m)
    (legal : b.Legal) (guarded : m.blocks[0]? = some none) (view : q.Borrow j x)
    (spare : q.size < q.cap) (ordinary : Object.Ordinary k)
    (safe : ∀ a, escapesCleanup (Catch.object a) k = false)
    (room : m.blocks.size+9*q.size+26 ≤ 2^31)
    (receiver : Eval p self m (.ptr s.loc) m) (argument : Eval p arg m (.loc x.loc) m)
    (allocate : b.allocations ≠ 0) (copy : b.copies ≠ 0)
    (next : ∀ out y, (q.push y).Borrow j x → y.value = x.value → y.root ≥ m.blocks.size →
      heap γ out ∗ usingPlan v pv γ s (q.push y) (Append.nextBudget b) ∗ R ⊢
        wp p (.live k (.unit :: vs) out) w Φ) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢
      wp p (.live (.eval (.call i pushName [self,arg]) :: k) vs m) w Φ := by
  refine (spec live plan legal guarded (.inl ⟨j,view⟩) ordinary safe room).unary
    receiver argument w Φ R ?_
  intro e out word
  rw [Push.post,ite_eq_left spare,Push.inCapacity,ite_eq_right allocate,ite_eq_right copy]
  unfold Push.appended
  iintro ⟨H,⟨%facts,U⟩,F⟩
  obtain ⟨rfl,rfl,_⟩ := facts
  simp only [resume,List.append_nil]
  iapply next out (Push.newItem m x) (view.push _) rfl (by simp [Push.newItem]) $$ [$H $U $F]

-- A signed, excessive request leaves the vector and plan intact, even
-- when allocation has been disabled.
example (spec : Reserve.Spec p v pv) (live : v.live s q m) (plan : pv.live q.plan m)
    (legal : b.Legal) (guarded : m.blocks[0]? = some none) (ordinary : Object.Ordinary k)
    (safe : ∀ a, escapesCleanup (Catch.object a) k = false)
    (room : m.blocks.size+9*q.size+26 ≤ 2^31) {n : Int} (fit : Fits n) (huge : n > limit)
    (receiver : Eval p self m (.ptr s.loc) m) (argument : Eval p arg m (.num n) m)
    (next : ∀ out, v.live s q out →
      heap γ out ∗ usingPlan v pv γ s q b ∗ Catch.rights γ (m.blocks.size+2) 73 ∗ R ⊢
        wp p (.live (.propagate (Catch.object (m.blocks.size+2)) :: k) vs out) w Φ) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢
      wp p (.live (.eval (.call i reserveName [self,arg]) :: k) vs m) w Φ := by
  refine (spec live plan legal guarded fit ordinary safe room).unary receiver argument w Φ R ?_
  intro e out word
  rw [Reserve.post,ite_eq_left huge]
  unfold rejected
  iintro ⟨H,⟨%facts,U,E⟩,F⟩
  obtain ⟨rfl,rfl,_,active,_⟩ := facts
  simp only [resume,List.append_nil]
  iapply next out active $$ [$H $U $E $F]

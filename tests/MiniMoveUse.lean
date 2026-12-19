import Theseus.Library.Mini.MoveAPI

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

variable {v : Mini.View} {pv : PlanView} {p : Program} {s t : Site} {m : Memory}
  {q r : Mini.State} {b : Budget} {f : Fresh} {i : Info} {self arg : Expr}
  {k : Code} {vs : Stack} {w : Word} {Φ : Post} {R : Assertion} {γ : GName} {j : Nat}
  {x : Item} (borrow : r.Borrow j x)

include borrow

-- The old element can now be observed through the new vector.
example (spec : Transfer.Constructor p v) (type : i.ty = ty) (donor : v.live t r f.before)
    (ref : Eval p arg f.destination (.loc t.loc) f.destination) (room : f.bs.size+6 ≤ 2^31)
    (next : ∀ out, Projection out x → v.live t (Mini.State.empty r.plan) out →
      heap γ out ∗ Transfer.pair v γ f.site r t (Mini.State.empty r.plan) ∗ R ⊢
        wp p (.live k vs out) w Φ) :
    heap γ f.before ∗ v.own γ t r ∗ R ⊢
      wp p (.live (.exec (Transfer.stmt f i arg) :: k) vs f.before) w Φ := by
  refine spec type donor ref room w Φ R ?_
  intro e out word
  unfold Transfer.moved Transfer.pair
  iintro ⟨H,⟨%facts,A,D⟩,F⟩
  obtain ⟨rfl,rfl,_,live,empty,_⟩ := facts
  ihave %access := v.inspect live borrow $$ [$H $A]
  simp only [resume,List.append_nil]
  unfold Transfer.pair at next
  iapply next out access empty $$ [$H $A $D $F]

-- Assignment retires the destination's old storage. The donor's
-- element identity is unchanged and the expression returns *this.
example (spec : Transfer.Assignment p v pv) (target : v.live s q m) (donor : v.live t r m)
    (plan : pv.live q.plan m) (legal : b.Legal) (shared : r.plan = q.plan)
    (apart : ∀ j, q.owns s j → ¬r.owns t j) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+2*q.size+2 ≤ 2^31)
    (recv : Eval p self m (.ptr s.loc) m) (ref : Eval p arg m (.loc t.loc) m)
    (next : ∀ out, Projection out x → Expired m out q.dynamic →
      heap γ out ∗ Transfer.owners v pv γ s r t (Mini.State.empty r.plan) (counted b q.items) ∗ R ⊢
        wp p (.live k (.loc s.loc :: vs) out) (w ++ releases q.items) Φ) :
    heap γ m ∗ Transfer.owners v pv γ s q t r b ∗ R ⊢
      wp p (.live (.eval (.call i assignName [self,arg]) :: k) vs m) w Φ := by
  refine (spec.assign target donor plan legal shared apart ordinary room).unary recv ref w Φ R ?_
  intro e out word
  unfold Transfer.assigned Transfer.owners Transfer.pair
  iintro ⟨H,⟨%facts,⟨A,D⟩,B⟩,F⟩
  obtain ⟨rfl,rfl,_,exactly,_,live,_,_,_⟩ := facts
  ihave %access := v.inspect live borrow $$ [$H $A]
  simp only [resume]
  unfold Transfer.owners Transfer.pair at next
  iapply next out access exactly $$ [$H $A $D $B $F]

-- Self assignment only needs the one original permission.
example (spec : Transfer.Assignment p v pv) (live : v.live s r m)
    (ordinary : Object.Ordinary k) (room : m.blocks.size+1 ≤ 2^31)
    (recv : Eval p self m (.ptr s.loc) m) (ref : Eval p arg m (.loc s.loc) m)
    (next : Projection (Method.padded m 1) x →
      heap γ (Method.padded m 1) ∗ v.own γ s r ∗ R ⊢
        wp p (.live k (.loc s.loc :: vs) (Method.padded m 1)) w Φ) :
    heap γ m ∗ v.own γ s r ∗ R ⊢
      wp p (.live (.eval (.call i assignName [self,arg]) :: k) vs m) w Φ := by
  refine (spec.self live ordinary room).unary recv ref w Φ R ?_
  intro e out word
  unfold Transfer.unchanged
  iintro ⟨H,⟨%facts,V⟩,F⟩
  obtain ⟨rfl,rfl,rfl,valid⟩ := facts
  ihave %access := v.inspect valid borrow $$ [$H $V]
  simp only [resume,List.append_nil]
  iapply next access $$ [$H $V $F]

omit borrow in
example : ¬(Mini.State.empty r.plan).Borrow j x := by
  simp [Mini.State.Borrow,Mini.State.empty]

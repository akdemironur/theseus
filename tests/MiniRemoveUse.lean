import Theseus.Library.Mini.RemoveAPI

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

variable {v : Mini.View} {pv : PlanView} {p : Program} {s : Site}
  {q : Mini.State} {x y : Item} {b : Budget} {k : Code} {vs : Stack}
  {w : Word} {Φ : Post} {R : Assertion} {i : Info} {m : Memory} {self : Expr}
  {γ : GName} (spec : Removals p v pv) (legal : b.Legal) (plan : pv.live q.plan m)
  (recv : Eval p self m (.ptr s.loc) m) (ordinary : Object.Ordinary k)

include spec legal plan recv ordinary

-- Removing the last element leaves earlier borrows usable and retires
-- the old last address even if the stored integer also occurs earlier.
example {j : Nat} (live : v.live s (q.push x) m) (borrow : q.Borrow j y)
    (room : m.blocks.size + 2 ≤ 2^31)
    (next : ∀ out, v.live s q out → Projection out y → out.blocks[x.root]? = some none →
      heap γ out ∗ usingPlan v pv γ s q b.record ∗ R ⊢
        wp p (.live k (.unit :: vs) out) (w ++ [x.entry]) Φ) :
    heap γ m ∗ usingPlan v pv γ s (q.push x) b ∗ R ⊢
      wp p (.live (.eval (.call i popName [self]) :: k) vs m) w Φ := by
  apply Remove.use spec.pop live plan legal ordinary room recv
  intro out valid _ step _ _
  have gone := step.freed x.root ⟨x,.head _,by simp [Item.owns]⟩
  rw [show counted b [x] = b.record from rfl,show releases [x] = [x.entry] from rfl]
  unfold usingPlan
  iintro ⟨H,⟨V,B⟩,F⟩
  ihave %access := v.inspect valid borrow $$ [$H $V]
  have go := next out valid access gone
  unfold usingPlan at go
  iapply go $$ [$H $V $B $F]

-- A second clear has an empty event word and only retires its receiver.
example (live : v.live s q.cleared m) (room : m.blocks.size + 1 ≤ 2^31)
    (next : ∀ out, v.live s q.cleared out → out.blocks.size = m.blocks.size + 1 →
      heap γ out ∗ usingPlan v pv γ s q.cleared b ∗ R ⊢ wp p (.live k (.unit :: vs) out) w Φ) :
    heap γ m ∗ usingPlan v pv γ s q.cleared b ∗ R ⊢
      wp p (.live (.eval (.call i clearName [self]) :: k) vs m) w Φ := by
  apply Remove.use spec.clear live plan legal ordinary room recv
  intro out valid _ step _ _
  change heap γ out ∗ usingPlan v pv γ s q.cleared b ∗ R ⊢
    wp p (.live k (.unit :: vs) out) (w ++ []) Φ
  rw [List.append_nil]
  exact next out valid step.size

-- A stale last identity cannot be justified by a surviving borrow.
omit spec legal plan recv ordinary in
example (live : v.live s (q.push x) m) (j : Nat) : ¬q.Borrow j x :=
  fun keep => Mini.State.removed (v.legal live) j x keep rfl

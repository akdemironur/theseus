import Theseus.Framework.MutableCall

/-! Recover the ordinary two-argument array contract when the relational
postcondition determines a unique result. Keep the suffix as a separate
linear resource throughout the call. -/
noncomputable section
namespace Theseus.Framework.Buffer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {fn : String} {valid : List Int → Prop}
  {update : List Int → List Int}

/-- The scalar placeholder is fixed to zero. Only the actual pointer and
length are passed to the C++ function. The callback still sees both
argument orders, the exact stack charge and any caller frame. -/
theorem Mutable.Contract.project {layout : Scalar.Layout Int} {domain : List Int → Int → Prop}
    {cost : Nat} {post : Mutable.Post}
    (run : Mutable.Contract p fn layout domain cost post)
    (args : ∀ a n, (layout a n 0).map Scalar.Arg.value = [.ptr a, .num n])
    (pre : ∀ xs, valid xs → domain xs 0)
    (result : ∀ xs ys v, valid xs → post xs 0 ys v → ys.length = xs.length →
      v = .unit ∧ ys = update xs) :
    Buffer.Contract p fn valid (fun _ => cost) update := by
  intro γ m a g xs info data count ptr len range ok room k vs
  have reads : List.Forall₂ (fun e v => Eval p e m v m) [data,count]
      ((layout a xs.length 0).map Scalar.Arg.value) := by
    rw [args]
    exact .cons ptr (.cons len .nil)
  refine (run γ m a g xs 0 info _ reads range (pre xs ok) room k vs).consequence .rfl ?_
  intro e out ev
  iintro ⟨%ys,%v,%facts,H⟩
  obtain ⟨exit,done,_,size,events,fp⟩ := facts
  obtain ⟨rfl,rfl⟩ := result xs ys v ok done size
  iframe H
  ipureintro
  exact ⟨exit,events,fp⟩

/-- Operate on a prefix of an allocated array. The rest need not satisfy
the prefix domain. Recombine ownership at the original boundary. -/
theorem Contract.onPrefix {cost : Nat → Nat}
    (run : Contract p fn valid cost update)
    (same : ∀ xs, valid xs → (update xs).length = xs.length)
    (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs tail : List Int)
    (info : Info) (data count : Expr)
    (ptr : Eval p data m (.ptr a) m) (len : Eval p count m (.num xs.length) m)
    (range : Range m a (xs ++ tail).length) (ok : valid xs)
    (room : m.blocks.size + cost xs.length ≤ 2^31) :
    Expression γ p (.call info fn [data,count]) m (slice γ a g (xs ++ tail))
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = [] ∧ Footprint m out a (cost xs.length)⌝ ∗
        slice γ a g (update xs ++ tail))) := by
  intro k vs
  have sub : Range m a xs.length :=
    range.sub (i := 0) (j := xs.length) (by simp)
  have action := run γ m a g xs info data count ptr len sub ok room k vs
  refine (action.frame (slice γ (advance a xs.length) g tail)).consequence (slice.split xs tail) ?_
  intro e out ev
  have join := slice.join (γ := γ) (a := a) (g := g) (update xs) tail
  rw [same xs ok] at join
  iintro ⟨⟨H,A⟩,B⟩
  iframe H
  iapply join $$ [$A $B]

/-- The canonical increasing arrangement of a finite integer list. -/
def arranged (xs : List Int) := xs.mergeSort (fun a b => decide (a ≤ b))

theorem arranged_unique {xs ys : List Int} (perm : ys.Perm xs)
    (ordered : ys.Pairwise (· ≤ ·)) : ys = arranged xs := by
  have sorted : (arranged xs).Pairwise (· ≤ ·) := by
    have s := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b))
      (by intros; simp_all; omega) (by intros; simp; omega) xs
    simpa [arranged] using s
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Int.le_antisymm) ordered sorted
    (perm.trans (List.mergeSort_perm xs _).symm)

variable {layout : Scalar.Layout Int} {cost : Nat} {frame : List Int → Int → List Int → Prop}
  {domain : List Int → Int → Prop}

theorem Mutable.Contract.ordered
    (run : Mutable.Contract p fn layout domain cost
      (fun xs k a v => frame xs k a ∧ v = .unit ∧ a.Perm xs ∧ a.Pairwise (· ≤ ·)))
    (args : ∀ a n, (layout a n 0).map Scalar.Arg.value = [.ptr a, .num n]) :
    Buffer.Contract p fn (fun xs => domain xs 0) (fun _ => cost) arranged :=
  run.project args (fun _ h => h) fun _ _ _ _ h _ => ⟨h.2.1, arranged_unique h.2.2.1 h.2.2.2⟩

theorem Mutable.Contract.determined
    (run : Mutable.Contract p fn layout domain cost
      (fun xs k a v => frame xs k a ∧ v = .unit ∧ a = update xs))
    (args : ∀ a n, (layout a n 0).map Scalar.Arg.value = [.ptr a, .num n]) :
    Buffer.Contract p fn (fun xs => domain xs 0) (fun _ => cost) update :=
  run.project args (fun _ h => h) fun _ _ _ _ h _ => h.2

end Theseus.Framework.Buffer

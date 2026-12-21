import Theseus.Framework.RangeMode

/-! Pure arguments leave memory unchanged. Evaluating any permutation of
    indexed expressions therefore pushes the corresponding values in reverse
    order. Their indices recover the original list even for equal arguments. -/
namespace Theseus.Framework.Buffer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {i : Info} {f : String}
  {args : List Expr} {values vs : Stack} {k : Code}

private theorem lookup_order (g : Nat → Value) (order : List Nat) {j : Nat}
    (mem : j ∈ order) : (order.zip (order.map g)).lookup j = some (g j) := by
  induction order with
  | nil => cases mem
  | cons a tail ih =>
    by_cases h : j = a
    · subst a
      simp
    · simp only [List.mem_cons, h, false_or] at mem
      simp [List.lookup_cons, show (j == a) = false by simp [h], ih mem]

private theorem collect_args (g : Nat → Value) {order indices : List Nat}
    (sub : indices ⊆ order) :
    indices.filterMap (fun j => (order.zip (order.map g)).lookup j) = indices.map g := by
  induction indices with
  | nil => rfl
  | cons j js ih =>
    rw [List.filterMap_cons, lookup_order g order (sub (by simp : j ∈ j :: js))]
    exact congrArg (List.cons _) (ih (fun _ h => sub (List.mem_cons_of_mem j h)))

/-- Every formal index is present. The default of getD is unreachable. -/
private theorem gather_args {order : List Nat} (perm : order.Perm (List.range values.length)) :
    gather order ((order.map (fun j => values[j]?.getD .unit)).reverse ++ vs) =
      (values,vs) := by
  have size : order.length = values.length := by simpa using perm.length_eq
  have len : (order.map (fun j => values[j]?.getD .unit)).reverse.length = order.length := by simp
  unfold gather
  simp only [List.take_left' len, List.drop_left' len, List.reverse_reverse, Prod.mk.injEq, and_true]
  rw [size, collect_args (sub := fun _ h => perm.mem_iff.mpr h)]
  apply List.ext_getElem (by simp)
  intro j _ bound
  simp [List.getElem?_eq_getElem bound]

private theorem push_args {xs : List (Expr × Nat)}
    (reads : List.Forall₂ (fun e v => Eval p e m v m) args values)
    (mem : xs ⊆ args.zipIdx) :
    To p (.live (xs.map (fun a => .eval a.1) ++ k) vs m)
      (.live k (((xs.map Prod.snd).map (fun j => values[j]?.getD .unit)).reverse ++ vs) m) := by
  induction xs generalizing vs with
  | nil => exact .refl
  | cons a tail ih =>
    have key := List.mem_zipIdx_iff_getElem?.mp (mem (by simp : a ∈ a :: tail))
    have hv := reads.getElem? a.2
    rw [key] at hv
    have first : Eval p a.1 m (values[a.2]?.getD .unit) m := by
      cases h : values[a.2]? <;> rw [h] at hv
      · exact False.elim hv
      · exact hv
    simp only [List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc]
    exact (first _ _).trans (ih (fun _ h => mem (List.mem_cons_of_mem a h)))

/-- Execute the operand prefix for any permutation, retaining the actual
    invoke instruction and restoring the caller stack beneath the values. -/
theorem call_args_order {xs : List (Expr × Nat)}
    (reads : List.Forall₂ (fun e v => Eval p e m v m) args values)
    (perm : xs.Perm args.zipIdx) :
    ∃ stack, To p (.live (callCode i f xs ++ k) vs m)
      (.live (.invoke i f (xs.map Prod.snd) :: k) stack m) ∧
      gather (xs.map Prod.snd) stack = (values,vs) := by
  simp only [callCode, List.append_assoc, List.singleton_append]
  refine ⟨_,push_args reads (fun _ h => perm.mem_iff.mp h),gather_args ?_⟩
  simpa only [List.zipIdx_map_snd, reads.length_eq, List.range_eq_range'] using perm.map Prod.snd

/-- The all-orders call rule for any number of silent, memory-preserving reads. -/
theorem wp_call_args {P : Assertion} {w : Word} {Φ : Post}
    (reads : List.Forall₂ (fun e v => Eval p e m v m) args values)
    (invoke : ∀ order stack, gather order stack = (values,vs) →
      P ⊢ wp p (.live (.invoke i f order :: k) stack m) w Φ) :
    P ⊢ wp p (.live (.eval (.call i f args) :: k) vs m) w Φ := by
  have all : ∀ xs, xs.Perm args.zipIdx →
      P ⊢ wp p (.live (callCode i f xs ++ k) vs m) w Φ := by
    intro xs perm
    obtain ⟨stack,path,eq⟩ := call_args_order (i := i) (f := f) (k := k) (vs := vs) reads perm
    exact path.wp (invoke _ _ eq)
  apply wp_call_orders
  intro u step
  cases step with
  | call => exact all _ (.refl _)
  | callOrder _ order => exact all _ order.1

end Theseus.Framework.Buffer

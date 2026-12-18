import Theseus.Permutations
import Theseus.Traversal

namespace Theseus

/-- The fixed machine already supplies the first schedule of a call.
    The indexed arguments avoid comparing expressions or conflating two
    occurrences of the same expression. -/
private def alternatives (p : Program) : State → List State
  | .live (.exec (.publish i data result payload rel acq) :: k) vs m =>
    [finishPublication i data result payload (MP.eval ⟨payload, rel, acq⟩ false) k vs m]
  | .live (.eval (.call i f args) :: k) vs m =>
    (orders (isMethod p f) args.zipIdx).tail.map fun xs => .live (callCode i f xs ++ k) vs m
  | .live (.eval (.construct i f args) :: k) vs m =>
    if f.startsWith "{}" then [] else
    (permutations args.zipIdx).tail.map fun xs => .live (ctorCode i f xs ++ k) vs m
  | .live (.eval (.binary i op a b) :: k) vs m =>
    let right := if reversible op then
      [State.live (.eval b :: .eval a :: .binary i op true :: k) vs m] else []
    Scalar.entries p i op a b k vs m ++
    match callTree? (.binary i op a b) with
    | none => right
    | some tree =>
      let flat := (permutations tree.leaves.zipIdx).tail.map fun xs =>
        State.live (scheduledCalls tree xs ++ k) vs m
      let nested := match nestedChains p tree with
        | none => []
        | some chains => (shuffles chains).map (nextStage tree [] k vs m)
      right ++ (flat ++ nested)
  | .live (.resumeScalar c :: k) (v :: vs) m => Scalar.more c v k vs m
  | .live (.binary _ op _ :: k) (.ptr x :: .ptr y :: vs) m =>
    if (op == "==" || op == "!=") && m.unspecifiedEq x y then
      [.live k (boolean (op == "==") :: vs) m]
    else []
  | _ => []

/-- Count movable arguments or call stages. With at most one entry no extra
    permutation can be suppressed, even if the user selected arity zero. -/
def choiceArity (p : Program) : State → Nat
  | .live (.eval (.call _ f args) :: _) _ _ => args.length - (isMethod p f).toNat
  | .live (.eval (.construct _ f args) :: _) _ _ =>
    if f.startsWith "{}" then 0 else args.length
  | .live (.eval e@(.binary ..) :: _) _ _ =>
    -- Count stages before enumerating. A deep chain can have just one
    -- leaf but several positions for an independent call.
    ((callTree? e).map fun tree => (callChains p tree).flatten.length).getD 0
  | _ => 0

private def fixedNext (p : Program) (s : State) : List State :=
  ((step p s).map Prod.snd).toList

/-- Test the bound before constructing the factorial list. Over the
    limit retain the selected path and mark the expansion incomplete. -/
def successors (p : Program) (arity : Nat) (s : State) : List State × Bool :=
  if choiceArity p s ≤ max 1 arity then
    (fixedNext p s ++ alternatives p s, true)
  else (fixedNext p s, false)

/-- Neither aggregate form introduces a choice of argument order. Choices
    inside a particular element remain available when that element runs. -/
theorem aggregate_successors (p : Program) (arity : Nat) (i : Info) (form : AggregateForm)
    (xs : List Expr) (k : Code) (vs : Stack) (m : Memory) :
    successors p arity (.live (.eval (.aggregate i form xs) :: k) vs m) =
      ([assembleAggregate i form xs k vs (aggregateSite p i k m)], true) := by
  simp [successors, choiceArity, fixedNext, alternatives, step, dispatch, evalExpr]

private theorem fixedNext_iff : t ∈ fixedNext p s ↔ Step p .fixed s t := by
  unfold fixedNext
  constructor
  · intro h
    cases hs : step p s with
    | none => simp [hs] at h
    | some pair =>
      obtain ⟨label, u⟩ := pair
      simp [hs] at h
      exact h.symm ▸ step_sound hs
  · intro h
    obtain ⟨_, hs⟩ := step_complete h
    simp [hs]

private theorem alternatives_sound (h : t ∈ alternatives p s) : Step p .all s t := by
  unfold alternatives at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    exact .missPublication rfl (MP.eval_sound _ false)
  · obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp h
    exact .callOrder rfl (mem_orders_iff.mp (List.mem_of_mem_tail hx))
  · split at h
    · contradiction
    · rename_i hn
      obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp h
      exact .ctorOrder rfl (Bool.eq_false_iff.mpr hn) (mem_permutations_iff.mp (List.mem_of_mem_tail hx))
  · dsimp only at h
    rcases List.mem_append.mp h with entry | h
    · obtain ⟨_, _, _, region, ready, rfl⟩ := Scalar.entries_iff.mp entry
      exact .scalarOrder rfl region ready
    split at h
    · split at h
      · obtain rfl := List.mem_singleton.mp h
        exact .rightFirst rfl (by assumption)
      · contradiction
    · rename_i tree ht
      rcases List.mem_append.mp h with hr | hm
      · split at hr
        · obtain rfl := List.mem_singleton.mp hr
          exact .rightFirst rfl (by assumption)
        · contradiction
      · rcases List.mem_append.mp hm with hf | hn
        · obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hf
          exact .interleave rfl ht (mem_permutations_iff.mp (List.mem_of_mem_tail hx))
        · split at hn
          · contradiction
          · rename_i chains hc
            obtain ⟨schedule, hs, rfl⟩ := List.mem_map.mp hn
            exact .nestedOrder rfl ht hc (mem_shuffles_iff.mp hs) (callPlan_iff.mpr rfl)
  · obtain ⟨_, _, ready, rfl⟩ := Scalar.more_sound h
    exact .scalarNext rfl ready
  · split at h
    · rename_i ok
      obtain rfl := List.mem_singleton.mp h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
      exact .onePastEq rfl ok.1 (Memory.unspecifiedEq_iff.mp ok.2)
    · contradiction
  · contradiction

theorem successors_sound (p : Program) (arity : Nat) (s t : State)
    (h : t ∈ (successors p arity s).1) : Step p .all s t := by
  have fixed : t ∈ fixedNext p s → Step p .all s t := by
    intro hs
    obtain ⟨_, he⟩ := step_complete (fixedNext_iff.mp hs)
    exact step_sound he
  unfold successors at h
  split at h
  · exact (List.mem_append.mp h).elim fixed alternatives_sound
  · exact fixed h

private theorem tree_plan (ht : callTree? (.binary i op a b) = some tree) :
    binaryCode i op a b = scheduledCalls tree tree.leaves.zipIdx := by
  have hr : reversible op = true := by
    cases h : reversible op
    · simp [callTree?, h, guard] at ht; contradiction
    · rfl
  have ok : op ≠ "&&" ∧ op ≠ "||" ∧ isAssign op = false := by
    simp [reversible] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst op <;> decide
  simp [binaryCode, ordinaryCode, ok.1, ok.2.1, ok.2.2, ht]

private theorem fixed_or_alternative (h : Step p .all s t) :
    Step p .fixed s t ∨ t ∈ alternatives p s := by
  cases h
  case missPublication hp =>
    right
    cases MP.eval_complete hp
    exact .head _
  case onePastEq he hu =>
    right
    simp [alternatives, Memory.unspecifiedEq_iff.mpr hu, he]
  case callOrder ho =>
    have hx := mem_orders_iff.mpr ho
    rw [orders_eq_cons] at hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact .inl .call
    · exact .inr (List.mem_map.mpr ⟨_, ht, rfl⟩)
  case ctorOrder hn hp =>
    have hx := mem_permutations_iff.mpr hp
    rw [permutations_eq_cons] at hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact .inl .construct
    · right
      simp only [alternatives, hn, Bool.false_eq_true, ite_false]
      exact List.mem_map.mpr ⟨_, ht, rfl⟩
  case scalarOrder region ready =>
    right
    rw [alternatives]
    exact List.mem_append.mpr (.inl (Scalar.entries_iff.mpr ⟨_,_,_,region,ready,rfl⟩))
  case scalarNext ready =>
    rcases Scalar.more_complete (k := _) (vs := _) (m := _) ready with fixed | more
    · exact .inl (.resumeScalar fixed)
    · exact .inr more
  case rightFirst hr =>
    right
    rw [alternatives]
    apply List.mem_append.mpr
    right
    simp only [hr, ite_true]
    split <;> simp
  case nestedOrder ht hc hs plan =>
    right
    rw [alternatives]
    apply List.mem_append.mpr
    right
    simp only [ht, hc]
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map.mpr
      ⟨_, mem_shuffles_iff.mpr hs, callPlan_iff.mp plan⟩))))
  case interleave ht hp =>
    have hx := mem_permutations_iff.mpr hp
    rw [permutations_eq_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact .inl (.binary (plan_iff.mpr (tree_plan ht)))
    · right
      rw [alternatives]
      apply List.mem_append.mpr
      right
      simp only [ht]
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, hm, rfl⟩))))
  all_goals left; constructor! <;> assumption

theorem successors_complete (p : Program) (arity : Nat) (s t : State)
    (hc : (successors p arity s).2 = true) (h : Step p .all s t) :
    t ∈ (successors p arity s).1 := by
  unfold successors at hc ⊢
  split
  · exact List.mem_append.mpr ((fixed_or_alternative h).imp_left fixedNext_iff.mpr)
  · rename_i hn
    simp [hn] at hc

def explore (p : Program) (nodes fuel arity : Nat) : Exploration :=
  traverse (successors p arity) nodes fuel (initial p)

theorem explore_sound (h : o ∈ (explore p nodes fuel arity).outcomes) : OutcomeOf p o :=
  traverse_sound (successors_sound p arity) h

theorem explore_complete (hc : (explore p nodes fuel arity).complete = true) (h : OutcomeOf p o) :
    o ∈ (explore p nodes fuel arity).outcomes := by
  obtain ⟨t, hr, hf⟩ := h
  exact traverse_complete (successors_complete p arity) hc hr hf

theorem explore_iff (hc : (explore p nodes fuel arity).complete = true) :
    o ∈ (explore p nodes fuel arity).outcomes ↔ OutcomeOf p o :=
  ⟨explore_sound, explore_complete hc⟩

end Theseus

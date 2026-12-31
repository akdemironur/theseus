import Theseus.Terminal.Transform

/-! A single before/after example separates the mutable contracts even
    though a partition may reorder elements on either side. -/
namespace Theseus.Terminal.TransformProbe
open Framework.Buffer.Mutable Transform

/-- The prefix recovers a predicate at every input value. For a
    partition, a matching element cannot occur in the suffix. -/
theorem signature_eq (op : Query.CountWhere.Op) (xs ys : List Int) (key : Int) (n : Nat)
    (h : (Transform.keyed op).accepts ⟨xs, ys, some (key,n)⟩ = true) :
    xs.map (selects op key) = xs.map (ys.take n).contains := by
  simp only [accepts] at h
  split at h
  · simp only [matchesCompact, decide_eq_true_eq] at h
    apply List.map_congr_left
    intro x hx
    simp [h.2.2.1, hx]
  · simp only [matchesSplit, decide_eq_true_eq] at h
    obtain ⟨_, _, perm, left, right⟩ := h
    apply List.map_congr_left
    intro x hx
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem]
    refine ⟨fun px => ?_, List.all_eq_true.mp left x⟩
    have mem := perm.mem_iff.mpr hx
    rw [← List.take_append_drop n ys, List.mem_append] at mem
    exact mem.resolve_right fun hd => by simpa [px] using List.all_eq_true.mp right x hd

private def ops : List Query.CountWhere.Op := [.ne, .eq, .lt, .le, .gt, .ge]

private theorem keyedCount (xs ys : List Int) (key : Int) (n : Nat) :
    (Transform.all.map (·.accepts ⟨xs, ys, some (key,n)⟩)).count true =
      ops.countP (fun op => (keyed op).accepts ⟨xs, ys, some (key,n)⟩) := by
  change (false :: false ::
    ops.map (fun op => (keyed op).accepts ⟨xs, ys, some (key,n)⟩)).count true = _
  simp [List.count_eq_countP, Function.comp_def]

/-- Every keyed answer to the CLI probe selects at most one contract. -/
theorem keyed_disjoint (ys : List Int) (n : Nat) :
    (Transform.all.map (·.accepts ⟨probe, ys, some (probeKey,n)⟩)).count true ≤ 1 := by
  rw [keyedCount]
  have distinct : (ops.map (fun op => probe.map (selects op probeKey))).Nodup := by decide
  apply Nat.le_trans _ (List.nodup_iff_count.mp distinct (probe.map (ys.take n).contains))
  rw [List.count_eq_countP, List.countP_map]
  apply List.countP_mono_left
  intro op _ h
  exact beq_iff_eq.mpr (signature_eq op _ _ _ _ h)

/-- No shorter input can separate all six predicates. In each ordering
    case the unchanged array and one of its boundaries is ambiguous. -/
theorem keyed_minimal (xs : List Int) (key : Int)
    (separatesAll : ∀ ys n,
      (Transform.all.map (·.accepts ⟨xs, ys, some (key,n)⟩)).count true ≤ 1) :
    3 ≤ xs.length := by
  match xs with
  | [] => have := separatesAll [] 0; contradiction
  | [x] =>
    have h := separatesAll [x] 0
    rcases Int.lt_trichotomy x key with hx | hx | hx
    all_goals simp +decide (disch := omega) [List.filter_cons, ite_eq_left, ite_eq_right,
      Transform.all, accepts, compacts, selects, matchesCompact, matchesSplit, List.count_cons] at h
  | [x,y] =>
    have h0 := separatesAll [x,y] 0
    have h1 := separatesAll [x,y] 1
    rcases Int.lt_trichotomy x key with hx | hx | hx <;>
      rcases Int.lt_trichotomy y key with hy | hy | hy
    all_goals simp +decide (disch := omega) [List.filter_cons, ite_eq_left, ite_eq_right,
      Transform.all, accepts, compacts, selects, matchesCompact, matchesSplit, List.count_cons] at h0 h1
  | _ :: _ :: _ :: _ => simp

private theorem sorted : probe.mergeSort (fun x y => decide (x ≤ y)) = probe :=
  List.mergeSort_of_pairwise (by decide)

theorem void_disjoint (ys : List Int) :
    (Transform.all.map (·.accepts ⟨probe, ys, none⟩)).count true ≤ 1 := by
  by_cases h : ys = [2,1,0]
  · subst ys
    simp only [Transform.all, List.map, Transform.accepts, sorted]
    decide
  · simp [Transform.all, Transform.accepts, probe, h, List.count_cons]
    split <;> decide

/-- Every selector accepts at least one concrete response to the probe. -/
theorem all_have_answers :
    let void := fun ys => (⟨probe, ys, none⟩ : Transform.Sample)
    let keyed := fun ys n => (⟨probe, ys, some (probeKey,n)⟩ : Transform.Sample)
    let examples := [void [2,1,0], void [0,1,2], keyed [0,2,2] 2, keyed [1,1,2] 1,
      keyed [0,1,2] 1, keyed [0,1,2] 2, keyed [2,1,0] 1, keyed [2,1,0] 2]
    (Transform.all.zipWith Transform.accepts examples).count true = Transform.all.length := by
  simp only [Transform.all, List.zipWith, Transform.accepts, sorted]
  decide

end Theseus.Terminal.TransformProbe

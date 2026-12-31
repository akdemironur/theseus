import Theseus.Terminal.Transform

/-! Each signature needs only one before/after example. The keyed writes
    need an input outside the domain of sort-012. -/
namespace Theseus.Terminal.TransformProbe
open Framework.Buffer.Mutable Transform

/-- The prefix recovers a predicate at every input value. For a
    partition, a matching element cannot occur in the suffix. -/
theorem signature_eq (mode : TransformMode) (op : Query.CountWhere.Op) (xs ys : List Int) (key : Int) (n : Nat)
    (h : (Transform.keyed mode op).accepts ⟨xs, ys, .boundary key n⟩ = true) :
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

private abbrev Choice := TransformMode × Query.CountWhere.Op

private def choices : List Choice :=
  [(.compact,.ne), (.compact,.eq), (.partition,.lt), (.partition,.le),
   (.partition,.gt), (.partition,.ge), (.compact,.lt), (.compact,.le),
   (.compact,.gt), (.compact,.ge), (.partition,.eq), (.partition,.ne)]

private def signature (c : Choice) : List Bool × Bool :=
  (probe.map (selects c.2 probeKey), !compacts c.1)

/-- On this input, every compaction changes multiplicity. A permutation
    therefore distinguishes the two policies for the same predicate. -/
private theorem policy_eq (mode : TransformMode) (op : Query.CountWhere.Op)
    (ys : List Int) (n : Nat)
    (h : (keyed mode op).accepts ⟨probe, ys, .boundary probeKey n⟩ = true) :
    (!compacts mode) = decide (ys.Perm probe) := by
  cases mode with
  | partition =>
    change matchesSplit (selects op probeKey) probe ys n = true at h
    rw [matchesSplit, decide_eq_true_eq] at h
    rw [decide_eq_true h.2.2.1]
    rfl
  | compact =>
    change matchesCompact (selects op probeKey) probe ys n = true at h
    rw [matchesCompact, decide_eq_true_eq] at h
    obtain ⟨len,bound,kept,tail⟩ := h
    have count := congrArg List.length kept
    rw [List.length_take, len, Nat.min_eq_left bound] at count
    have out : ys = probe.filter (selects op probeKey) ++ probe.drop n := by
      rw [← kept, ← tail, List.take_append_drop]
    rw [out, count]
    cases op <;> decide

private theorem keyedCount (xs ys : List Int) (key : Int) (n : Nat) :
    (Transform.all.map (·.accepts ⟨xs, ys, .boundary key n⟩)).count true =
      choices.countP (fun c => (keyed c.1 c.2).accepts ⟨xs, ys, .boundary key n⟩) := by
  change (false :: false ::
    (choices.map (fun c => (keyed c.1 c.2).accepts ⟨xs, ys, .boundary key n⟩)) ++
    (List.replicate 14 false)).count true = _
  simp [List.count_eq_countP, Function.comp_def]

/-- Every answer with a returned boundary selects at most one contract. -/
theorem keyed_disjoint (ys : List Int) (n : Nat) :
    (Transform.all.map (·.accepts ⟨probe, ys, .boundary probeKey n⟩)).count true ≤ 1 := by
  rw [keyedCount]
  have distinct : (choices.map signature).Nodup := by decide
  apply Nat.le_trans _ (List.nodup_iff_count.mp distinct
    (probe.map (ys.take n).contains, decide (ys.Perm probe)))
  rw [List.count_eq_countP, List.countP_map]
  apply List.countP_mono_left
  intro c _ h
  exact beq_iff_eq.mpr (Prod.ext (signature_eq c.1 c.2 _ _ _ _ h) (policy_eq c.1 c.2 _ _ h))

/-- If the selected elements already form a prefix, leaving the input
    unchanged satisfies both the compact and partition contracts. -/
private theorem overlap (xs : List Int) (key : Int) (op : Query.CountWhere.Op) (n : Nat)
    (bound : n ≤ xs.length)
    (left : (xs.take n).all (selects op key) = true)
    (right : (xs.drop n).all (!selects op key ·) = true)
    (unique : (Transform.all.map (·.accepts ⟨xs,xs,.boundary key n⟩)).count true ≤ 1) : False := by
  have eq : xs.filter (selects op key) = xs.take n := by
    have tail : (xs.drop n).filter (selects op key) = [] := by
      simpa [List.filter_eq_nil_iff, List.all_eq_true] using right
    conv => lhs; rw [← List.take_append_drop n xs]
    rw [List.filter_append, tail, List.append_nil, List.filter_eq_self.mpr (List.all_eq_true.mp left)]
  have kept : (keyed .compact op).accepts ⟨xs,xs,.boundary key n⟩ = true := by
    change matchesCompact _ _ _ _ = true
    rw [matchesCompact, decide_eq_true_eq]
    exact ⟨rfl,bound,eq.symm,rfl⟩
  have split : (keyed .partition op).accepts ⟨xs,xs,.boundary key n⟩ = true := by
    change matchesSplit _ _ _ _ = true
    rw [matchesSplit, decide_eq_true_eq]
    exact ⟨rfl,bound,List.Perm.refl _,left,right⟩
  cases op <;>
    simp only [Transform.all, List.map, kept, split, List.count_cons, beq_self_eq_true, ite_true] at unique <;>
    omega

/-- A tail of length at most two must omit a comparison class. -/
private theorem missing (xs : List Int) (key : Int) (short : xs.length < 3) :
    ∃ op, xs.all (!selects op key ·) = true := by
  match xs with
  | [] => exact ⟨.lt,rfl⟩
  | [x] =>
    by_cases h : x < key
    · exact ⟨.gt, by simp [selects]; omega⟩
    · exact ⟨.lt, by simp [selects,h]⟩
  | [x,y] =>
    by_cases l : x < key ∨ y < key
    · by_cases g : key < x ∨ key < y
      · exact ⟨.eq, by simp [selects]; omega⟩
      · exact ⟨.gt, by simp [selects]; omega⟩
    · exact ⟨.lt, by simp [selects]; omega⟩
  | _ :: _ :: _ :: _ => simp at short; omega

/-- On a shorter input, one predicate selects only the first element or
    nothing. Either way both policies accept the unchanged buffer. -/
theorem keyed_minimal (xs : List Int) (key : Int)
    (separatesAll : ∀ ys n,
      (Transform.all.map (·.accepts ⟨xs, ys, .boundary key n⟩)).count true ≤ 1) :
    4 ≤ xs.length := by
  apply Nat.le_of_not_gt
  intro short
  cases xs with
  | nil => exact overlap [] key .lt 0 (by decide) rfl rfl (separatesAll [] 0)
  | cons x tail =>
    obtain ⟨op,h⟩ := missing tail key (by simp at short; omega)
    cases hx : selects op key x with
    | true => exact overlap (x :: tail) key op 1 (by simp) (by simpa using hx) h (separatesAll _ 1)
    | false => exact overlap (x :: tail) key op 0 (by simp) rfl (by simp [hx,h]) (separatesAll _ 0)

private def plainOutputs (xs : List Int) : List (List Int) :=
  [xs.reverse, xs.mergeSort (fun x y => decide (x ≤ y)), MapOp.delay.output xs,
   MapOp.rotateLeft.output xs, MapOp.rectify.output xs,
   MapOp.numberRows.output xs, MapOp.reflect.output xs,
   MapOp.pairMin.output xs, MapOp.pairMax.output xs,
   MapOp.markRise.output xs, MapOp.markFall.output xs,
   MapOp.markChange.output xs, MapOp.markEqual.output xs]

private theorem separates_plain (xs : List Int)
    (colors : xs.all (fun x => 0 ≤ x && x ≤ 2) = true) :
    (∀ ys, (Transform.all.map (·.accepts ⟨xs, ys, .plain⟩)).count true ≤ 1) ↔
    (plainOutputs xs).Nodup := by
  rw [List.nodup_iff_count]
  simp only [Transform.all, List.map, Transform.accepts, plainOutputs, colors, Bool.true_and,
    List.count_cons, List.count_nil, beq_true, Bool.false_eq_true, ite_false, Nat.add_zero,
    BEq.comm (α := List Int)]

/-- Reversal coincides with rotation on every list shorter than three. -/
theorem plain_minimal (xs : List Int)
    (separatesAll : ∀ ys, (Transform.all.map (·.accepts ⟨xs, ys, .plain⟩)).count true ≤ 1) :
    3 ≤ xs.length := by
  apply Nat.le_of_not_gt
  intro short
  have eq : MapOp.rotateLeft.output xs = xs.reverse := by
    match xs with
    | [] | [_] | [_,_] => rfl
    | _::_::_::_ => simp at short; omega
  have h := separatesAll xs.reverse
  simp only [Transform.all, List.map, Transform.accepts, eq, List.count_cons,
    beq_self_eq_true, ite_true] at h
  omega

private theorem color (x : Int) (hx : 0 ≤ x ∧ x ≤ 2) :
    x = 0 ∨ x = 1 ∨ x = 2 := by omega

/-- Among the 27 triples in the domain of sort-012, only one separates
    every plain contract. Only two triples need sorting to decide this. -/
theorem plain_shortest (xs : List Int)
    (colors : xs.all (fun x => 0 ≤ x && x ≤ 2) = true)
    (size : xs.length = 3) :
    (∀ ys, (Transform.all.map (·.accepts ⟨xs, ys, .plain⟩)).count true ≤ 1) ↔
    xs = [0,2,1] := by
  rw [separates_plain xs colors]
  match xs with
  | [x,y,z] =>
    simp at colors
    have sort021 : ([0,2,1] : List Int).mergeSort (fun x y => decide (x ≤ y)) = [0,1,2] := by
      simp [List.mergeSort]
    have sort201 : ([2,0,1] : List Int).mergeSort (fun x y => decide (x ≤ y)) = [0,1,2] := by
      simp [List.mergeSort]
    rcases color x colors.1 with rfl|rfl|rfl <;>
      rcases color y colors.2.1 with rfl|rfl|rfl <;>
        rcases color z colors.2.2 with rfl|rfl|rfl <;>
          simp only [plainOutputs, sort021, sort201] <;> decide
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at size

theorem plain_disjoint (ys : List Int) :
    (Transform.all.map (·.accepts ⟨plainProbe, ys, .plain⟩)).count true ≤ 1 :=
  (plain_shortest plainProbe (by decide) rfl).mpr rfl ys

/-- Keep the original four-cell prompt usable for older clients. -/
theorem void_disjoint (ys : List Int) :
    (Transform.all.map (·.accepts ⟨probe, ys, .plain⟩)).count true ≤ 1 := by
  apply (separates_plain probe (by decide)).mpr _ ys
  have sorted : probe.mergeSort (fun x y => decide (x ≤ y)) = [0,1,1,2] := by
    simp [probe, List.mergeSort]
  rw [plainOutputs, sorted]
  decide

private def updateOutputs (xs : List Int) (k : Int) : List (List Int) :=
  [UpdateOp.zeroPrefix.output xs k, UpdateOp.zeroSuffix.output xs k,
   UpdateOp.indexPrefix.output xs k, UpdateOp.indexSuffix.output xs k,
   UpdateOp.fill.output xs k, UpdateOp.zeroKey.output xs k, UpdateOp.classify.output xs k,
   UpdateOp.clampMin.output xs k, UpdateOp.clampMax.output xs k]

private theorem separates_updates (xs : List Int) (k : Int) :
    (∀ ys, (Transform.all.map (·.accepts ⟨xs, ys, .write k⟩)).count true ≤ 1) ↔
    (updateOutputs xs k).Nodup := by
  rw [List.nodup_iff_count]
  simp only [Transform.all, List.map, Transform.accepts, updateOutputs,
    List.count_cons, List.count_nil, beq_true, Bool.false_eq_true, ite_false, Nat.add_zero,
    BEq.comm (α := List Int)]

/-- For keyed writes with no returned boundary, three cells suffice. -/
theorem update_disjoint (ys : List Int) :
    (Transform.all.map (·.accepts ⟨updateProbe, ys, .write updateKey⟩)).count true ≤ 1 :=
  (separates_updates updateProbe updateKey).mpr (by decide) ys

/-- Zeroing and writing indices coincide on an empty suffix or a
    prefix whose only possible member is index zero. -/
theorem update_key_bounds (xs : List Int) (k : Int)
    (separatesAll : ∀ ys, (Transform.all.map (·.accepts ⟨xs, ys, .write k⟩)).count true ≤ 1) :
    2 ≤ k ∧ k < xs.length := by
  have distinct := (separates_updates xs k).mp separatesAll
  constructor <;> apply Decidable.byContradiction <;> intro bad
  · have eq : UpdateOp.zeroPrefix.output xs k = UpdateOp.indexPrefix.output xs k := by
      unfold UpdateOp.output
      apply List.map_congr_left
      intro j _
      change (if (j : Int) < k then 0 else cell xs j) =
        (if (j : Int) < k then (j : Int) else cell xs j)
      split <;> omega
    simp [updateOutputs, eq] at distinct
  · have eq : UpdateOp.zeroSuffix.output xs k = UpdateOp.indexSuffix.output xs k := by
      unfold UpdateOp.output
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      change (if k ≤ (j : Int) then 0 else cell xs j) =
        (if k ≤ (j : Int) then (j : Int) else cell xs j)
      split <;> omega
    simp [updateOutputs, eq] at distinct

/-- On a legal sort-012 input every possible separating key would make
    clamping from below identical to filling the whole buffer. -/
theorem no_shared_update_probe (xs : List Int) (k : Int) (small : ∀ x ∈ xs, x ≤ 2) :
    ¬ ∀ ys, (Transform.all.map (·.accepts ⟨xs, ys, .write k⟩)).count true ≤ 1 := by
  intro separatesAll
  have lower := (update_key_bounds xs k separatesAll).1
  have distinct := (separates_updates xs k).mp separatesAll
  have eq : UpdateOp.fill.output xs k = UpdateOp.clampMin.output xs k := by
    unfold UpdateOp.output
    apply List.map_congr_left
    intro j hj
    have bound := small _ (cell_mem (List.mem_range.mp hj))
    change k = if cell xs j < k then k else cell xs j
    split <;> omega
  simp [updateOutputs, eq] at distinct

theorem update_minimal (xs : List Int) (k : Int)
    (separatesAll : ∀ ys, (Transform.all.map (·.accepts ⟨xs, ys, .write k⟩)).count true ≤ 1) :
    3 ≤ xs.length := by
  have := update_key_bounds xs k separatesAll
  omega

/-- Every shortest separating input must use the same scalar. -/
theorem update_shortest_key (xs : List Int) (k : Int) (short : xs.length = 3)
    (separatesAll : ∀ ys, (Transform.all.map (·.accepts ⟨xs, ys, .write k⟩)).count true ≤ 1) :
    k = 2 := by
  have := update_key_bounds xs k separatesAll
  omega

/-- A triple containing the key either lies on one side of it or contains
    one value on each side. In the first case a clamp fills the buffer.
    In the second, the last cell determines which suffix update collides. -/
private theorem update_collision (a b c : Int) (hit : (2 : Int) ∈ [a,b,c]) :
    let xs := [a,b,c]
    UpdateOp.zeroSuffix.output xs 2 = UpdateOp.zeroKey.output xs 2 ∨
    UpdateOp.indexSuffix.output xs 2 = UpdateOp.clampMin.output xs 2 ∨
    UpdateOp.indexSuffix.output xs 2 = UpdateOp.clampMax.output xs 2 ∨
    UpdateOp.fill.output xs 2 = UpdateOp.clampMin.output xs 2 ∨
    UpdateOp.fill.output xs 2 = UpdateOp.clampMax.output xs 2 := by
  let floor := fun x : Int => if x < 2 then 2 else x
  let cap := fun x : Int => if 2 < x then 2 else x
  let zero := fun x : Int => if x = 2 then 0 else x
  change [a,b,0] = [zero a, zero b, zero c] ∨
    [a,b,2] = [floor a, floor b, floor c] ∨
    [a,b,2] = [cap a, cap b, cap c] ∨
    [2,2,2] = [floor a, floor b, floor c] ∨
    [2,2,2] = [cap a, cap b, cap c]
  simp at hit
  simp [floor, cap, zero]
  grind

theorem update_shortest_omits_key (xs : List Int) (k : Int) (short : xs.length = 3)
    (separatesAll : ∀ ys, (Transform.all.map (·.accepts ⟨xs, ys, .write k⟩)).count true ≤ 1) :
    k ∉ xs := by
  have key := update_shortest_key xs k short separatesAll
  subst k
  have distinct := (separates_updates xs 2).mp separatesAll
  intro hit
  match xs with
  | [a,b,c] =>
    rcases update_collision a b c hit with eq | eq | eq | eq | eq <;>
      simp [updateOutputs, eq] at distinct
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at short

/-- A fourth cell distinguishes all nine updates from one another and
    from returning the input unchanged. -/
theorem update_effect_disjoint :
    let xs := updateEffectProbe
    xs.length = 4 ∧
    (∀ ys, (Transform.all.map (·.accepts ⟨xs, ys, .write updateKey⟩)).count true ≤ 1) ∧
    (Transform.all.map (·.accepts ⟨xs, xs, .write updateKey⟩)).count true = 0 :=
  ⟨by decide, (separates_updates _ _).mpr (by decide), by decide⟩

/-- Even requiring just zero-key to change the input forces a fourth cell. -/
theorem update_effect_minimal (xs : List Int) (k : Int)
    (separatesAll : ∀ ys, (Transform.all.map (·.accepts ⟨xs, ys, .write k⟩)).count true ≤ 1)
    (changed : UpdateOp.zeroKey.output xs k ≠ xs) : 4 ≤ xs.length := by
  have lower := update_minimal xs k separatesAll
  apply Nat.le_of_not_gt
  intro short
  have absent := update_shortest_omits_key xs k (by omega) separatesAll
  apply changed
  apply cell_ext (UpdateOp.output_length _ _ _)
  intro j hj
  rw [UpdateOp.output_length] at hj
  rw [UpdateOp.output, cell, List.getElem?_map, List.getElem?_range hj]
  change (if cell xs j = k then 0 else cell xs j) = cell xs j
  have ne : cell xs j ≠ k := fun h => absent (h ▸ cell_mem hj)
  simp [ne]

/-- Every selector accepts a concrete response to its signature's probe. -/
theorem all_have_answers :
    let void := fun ys => (⟨plainProbe, ys, .plain⟩ : Transform.Sample)
    let keyed := fun ys n => (⟨probe, ys, .boundary probeKey n⟩ : Transform.Sample)
    let write := fun ys => (⟨updateProbe, ys, .write updateKey⟩ : Transform.Sample)
    let examples := [void [1,2,0], void [0,1,2], keyed [0,2,2,1] 2, keyed [1,1,2,1] 2,
      keyed [0,1,2,1] 1, keyed [1,0,1,2] 3, keyed [2,1,0,1] 1, keyed [1,2,1,0] 3,
      keyed [0,0,2,1] 1, keyed [1,0,1,1] 3, keyed [2,0,2,1] 1, keyed [1,2,1,1] 3,
      keyed [1,1,0,2] 2, keyed [0,2,1,1] 2, void [0,0,2], void [2,1,0],
      void [0,2,1], void [1,2,3], void [0,2,0],
      void [0,1,1], void [2,2,1], void [1,0,0], void [0,1,0],
      void [1,1,0], void [0,0,0],
      write [0,0,4], write [1,3,0], write [0,1,4], write [1,3,2],
      write [2,2,2], write [1,3,4], write [0,1,1], write [2,3,4], write [1,2,2]]
    (Transform.all.zipWith Transform.accepts examples).count true = Transform.all.length := by
  have sorted : plainProbe.mergeSort (fun x y => decide (x ≤ y)) = [0,1,2] := by
    simp [plainProbe, List.mergeSort]
  simp only [Transform.all, List.zipWith, Transform.accepts, sorted]
  decide

end Theseus.Terminal.TransformProbe

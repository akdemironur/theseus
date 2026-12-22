import Theseus.Framework.DiscoverRegion

/-! Lift an observation to a contiguous part of an input. Direction is
    determined by arithmetic entry and exit constraints. This construction
    knows nothing about the meaning of a particular scalar result. -/
namespace Theseus.Framework.Buffer.Discovery
open Linear Mutable

/-- Try the head of each nonempty group before spending
the remaining budget in source order. With at most three groups, even
conditional strengthening leaves one slot for the unstrengthened head. -/
def replayOrder (groups : List (List (List String))) (conditions : List String := []) :
    List (List String) :=
  let first := groups.filterMap (·.head?)
  let order := (first ++ groups.flatten).eraseDups
  let strengthened := if conditions.isEmpty then [] else
    (order.take 3).map (conditions ++ ·)
  (strengthened ++ order).eraseDups.take 4

theorem dropPrevious {xs : List Int} {i : Nat} (h : 0 < i) (k : i ≤ xs.length) :
    xs.drop (i-1) = cell xs (i-1) :: xs.drop i := by
  have ok : i-1 < xs.length := by omega
  rw [List.drop_eq_getElem_cons ok, Nat.sub_add_cancel h]
  simp [cell, List.getElem?_eq_getElem ok]

/-- A symbolic index has bounds only after introduction. Instantiate
    the old pointwise facts there before simplifying both sides of the
    step, so earlier cells retain the same meaning after normalization. -/
macro "discovery_cells" : tactic =>
  `(tactic| focus
    unfold Each
    intros
    try simp only [List.length_set] at *
    try simp (disch := ((try simp only [List.length_set]); omega)) only [cell_set, ite_self]
    all_goals (
      mut_instances
      simp (disch := omega) only [take_succ_cell, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.count_append, List.countP_append, List.count_singleton,
        List.countP_singleton, Int.max_def, Int.min_def] at *
      all_goals grind only))

/-- Small equational vocabulary for one observed slice. Only invoked
    on residual pure goals. Arithmetic and branching remain checked. -/
macro "discovery_pure" : tactic =>
  `(tactic| focus
    mut_pure
    all_goals try simp only [Int.max_def, Int.min_def] at *
    all_goals try mut_pointwise
    all_goals try discovery_cells
    all_goals (
      try simp (disch := omega) only [List.take_of_length_le, List.drop_eq_nil_of_le,
        take_succ_cell, dropPrevious, List.count_append, List.countP_append,
        List.count_singleton, List.countP_singleton, List.count_cons, List.countP_cons,
        List.count_nil, List.countP_nil, beq_iff_eq, decide_eq_true_eq, List.take_zero,
        List.all_nil, List.any_nil, List.all_cons, List.any_cons,
        List.all_append, List.any_append, Bool.and_eq_true_iff, Bool.or_eq_true_iff,
        List.reverse_append, List.reverse_singleton, List.reverse_nil, List.singleton_append,
        List.findIdx_cons, List.findIdx_nil, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Int.max_def, Int.min_def,
        (show ∀ (i : Nat) (a : List Int), i = 0 → a.drop i = a by
          intro i a h; rw [h, List.drop_zero]),
        List.length_append, List.length_singleton, List.length_take, List.drop_zero, List.length_drop, List.filter_append, List.filter_cons] at *
      all_goals try (first | mut_pointwise | grind only)))

def Space.observations (s : Space) (domain : List Form) (p : Proposal)
    (scalar : Option String := none) :
    Except String (List String) := do
  let some ret := s.plan.ret | return []
  let v ← s.expression #["s.1"] true ret
  let initial := s.images s.plan.locals
  let known := domain ++ [(s.axis 0).mul (-1)]
  let hs := s.natural ++ domain ++ p.invariant
  let ends := s.regions s.plan.guard false
  let n := s.axis 0
  let mut out := []
  for (id,j) in s.ids.zipIdx do
    if j < 2 || s.signed.contains id then continue
    let idx := s.axis j
    let some start := idx.subst initial | continue
    -- A fixed input slice cannot explain a changing return expression.
    if scalar.isSome then
      if let some result := s.affine ret then
        if s.plan.paths.any (fun path =>
          let imgs := s.images path.values
          idx.subst imgs == some idx && (result.subst imgs).any (· != result)) then continue
    let i ← s.coordinate id false
    let make := fun (op : String) =>
      let slice := "(xs." ++ op ++ " " ++ i ++ ") key"
      match scalar with
      | some name => v ++ " = " ++ name ++ " " ++ slice
      | none => "result " ++ slice ++ " (s.1." ++ op ++ " " ++ i ++ ") (.num " ++ v ++ ")"
    if entails known start && ends.all (fun e => entails (hs ++ e) (n.minus idx)) then
      out := make "take" :: out
    if entails known (n.minus start) && ends.all (fun e => entails (hs ++ e) idx) then
      out := make "drop" :: out
  return out.reverse

/-- Try shifted specifications at each possible unsigned boundary with
    every other local. A scalar which changes while the boundary is
    stationary cannot in general be a function of that boundary. -/
def Space.boundaryFacts (s : Space) (domain : List Form) (p : Proposal)
    (functions : List String) : Except String (List String) := do
  if functions.isEmpty then return []
  let known := domain ++ [(s.axis 0).mul (-1)]
  let hs := s.natural ++ domain ++ p.invariant
  let initial := s.images s.plan.locals
  let mut terms := #[]
  for (id,j) in s.ids.zipIdx do
    if j < 2 || s.signed.contains id then continue
    let idx := s.axis j
    let some start := idx.subst initial | continue
    if !entails known start then continue
    unless (s.regions s.plan.guard false).all (fun e =>
        entails (hs ++ e) ((s.axis 0).minus idx)) do continue
    for (other,_) in s.plan.locals do
      if other == id then continue
      if s.plan.paths.any (fun path =>
        idx.subst (s.images path.values) == some idx &&
        path.values.lookup other != some (.var other)) then continue
      let target ← s.coordinate other
      let cursor ← s.coordinate id false
      for name in functions do
        terms := terms.push (target ++ " = " ++ name ++ " xs key " ++ cursor)
  return terms.toList

end Theseus.Framework.Buffer.Discovery

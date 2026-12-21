import Theseus.Framework.DiscoverRegion

/-! Lift an observation to a contiguous part of an input. Direction is
    determined by arithmetic entry and exit constraints. This construction
    knows nothing about the meaning of a particular scalar result. -/
namespace Theseus.Framework.Buffer.Discovery
open Linear Mutable

theorem dropPrevious {xs : List Int} {i : Nat} (h : 0 < i) (k : i ≤ xs.length) :
    xs.drop (i-1) = cell xs (i-1) :: xs.drop i := by
  have ok : i-1 < xs.length := by omega
  rw [List.drop_eq_getElem_cons ok, Nat.sub_add_cancel h]
  simp [cell, List.getElem?_eq_getElem ok]

/-- Small equational vocabulary for one observed slice. Only invoked
    on residual pure goals. Arithmetic and branching remain checked. -/
macro "discovery_pure" : tactic =>
  `(tactic| focus
    mut_pure
    all_goals try simp only [Int.max_def, Int.min_def] at *
    all_goals try mut_pointwise
    all_goals try (
      try simp (disch := omega) only [List.take_of_length_le, List.drop_eq_nil_of_le,
        take_succ_cell, dropPrevious, List.count_append, List.countP_append,
        List.count_singleton, List.countP_singleton, List.count_cons, List.countP_cons,
        List.count_nil, List.countP_nil, beq_iff_eq, decide_eq_true_eq, List.take_zero,
        List.all_nil, List.any_nil, List.all_cons, List.any_cons,
        List.all_append, List.any_append, Bool.and_eq_true_iff, Bool.or_eq_true_iff,
        (show ∀ (i : Nat) (a : List Int), i = 0 → a.drop i = a by
          intro i a h; rw [h, List.drop_zero]),
        List.length_append, List.length_singleton, List.length_take, List.drop_zero, List.length_drop, List.filter_append, List.filter_cons] at *
      grind only))

def Space.observations (s : Space) (domain : List Form) (p : Proposal) :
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
    let i ← s.coordinate id false
    let make := fun (op : String) =>
      "result (xs." ++ op ++ " " ++ i ++ ") key (s.1." ++ op ++ " " ++ i ++ ") (.num " ++ v ++ ")"
    if entails known start && ends.all (fun e => entails (hs ++ e) (n.minus idx)) then
      out := make "take" :: out
    if entails known (n.minus start) && ends.all (fun e => entails (hs ++ e) idx) then
      out := make "drop" :: out
  return out.reverse

end Theseus.Framework.Buffer.Discovery

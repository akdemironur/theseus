import Theseus.Framework.Discover

/-! Simplifying a compound observation only in the goal can obscure
    the same observation carried by the old cell invariant. Instantiate
    that invariant before normalizing both sides. -/
namespace Theseus.Framework.Buffer.Discovery.Region.Normalize
open Mutable

scoped macro_rules
  | `(tactic| mut_pointwise) => `(tactic| focus
    try unfold Each
    intros
    try simp only [List.length_set, List.length_reverse] at *
    all_goals try simp (disch := ((try simp only [List.length_set, List.length_reverse]); omega))
      only [cell_set, cell_reverse, ite_self]
    all_goals (
      mut_instances
      try simp (disch := omega) only [cell_reverse, cell_set, ↓reduceIte, List.length_reverse,
        List.length_set, List.length_take, Nat.min_eq_left, Nat.min_eq_right] at *
      first | omega | grind only))

end Theseus.Framework.Buffer.Discovery.Region.Normalize

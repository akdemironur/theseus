import Theseus.Logic.Hoare

/-! Composition tactics shared by the different source fragments. They
elaborate the supplied rules at the current goal, including the caller's
continuation. No evaluator or example database is attached. -/
namespace Theseus.Logic

macro "cpp_apply " rule:term : tactic => `(tactic| apply $rule)
macro "cpp_range" : tactic =>
  `(tactic| ((try simp only [Fits] at *) <;> omega))
macro "cpp_frame " rule:term " with " frame:term : tactic =>
  `(tactic| exact Triple.frame $rule $frame)
macro "cpp_call " rule:term " with " frame:term : tactic =>
  `(tactic| apply Triple.use (Triple.frame $rule $frame))
macro "cpp_loop " rule:term " invariant " inv:term : tactic =>
  `(tactic| apply $rule (I := $inv))

theorem To.compose {p : Program} {s t u : State} (h : To p s t) (g : To p t u) :
    To p s u := h.trans g

syntax "cpp_steps " "[" term,+ "]" : tactic
macro_rules
  | `(tactic| cpp_steps [$r]) => `(tactic| exact $r)
  | `(tactic| cpp_steps [$r, $rs,*]) =>
    `(tactic| (refine To.compose $r ?_; cpp_steps [$rs,*]))

end Theseus.Logic

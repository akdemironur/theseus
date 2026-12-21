import Theseus.Framework.Inspect
import Theseus.Framework.Automatic.Gate
import Theseus.Framework.VCMode
import Theseus.Library.Tutorial.Library

namespace Theseus.Tests.Inspect
open Logic Library.Tutorial

theorem award {p : Program} (link : Header.Linked library p) (n : Int)
    (input : Fits n) (doubled : Fits ((n + 3) * 2)) :
    cpp_ref p "award" [n ↦ n + 3] returns (n + 3) * 2 := by
  cpp_inspect
    | cpp_probe_at [] => assumption
    | cpp_replay_at [] => cpp_enter using link
  cpp_resume

theorem both (A B : Prop) (a : A) (b : B) : A ∧ B := by
  cpp_inspect
    | cpp_replay_at [] => constructor
    | cpp_probe_at [0] => exact a
    | cpp_replay_at [1] => exact b
  exact a

end Theseus.Tests.Inspect

namespace Theseus.Tests.Inspect
open Framework Framework.Buffer

theorem branch {p : Program} {c : Input} {env : Env} {xs : List Int} {used : Nat} {ss : List Stmt}
    {test : Expr} {x y : Stmt} {post : PostState} (path : Prop) [Decidable path]
    (guard : Read p c env xs test (boolean (decide path)))
    (yes : path → Runs p c env used xs (x :: ss) post)
    (no : ¬ path → Runs p c env used xs (y :: ss) post) :
    Runs p c env used xs (.branch test x y :: ss) post := by
  cpp_inspect
    | cpp_replay_at [] => cpp_vc_if path
    | cpp_probe_at [1] => exact no
    | cpp_replay_at [2] => exact no
    | cpp_replay_at [0] => exact guard
  cpp_replay "branch.positive" => exact yes

open Lean Elab Tactic in
theorem dropped : True ∧ True := by
  cpp_inspect
    | cpp_replay_at [] =>
      constructor
      run_tac setGoals [(← getMainGoal)]
  exact ⟨True.intro, True.intro⟩

open Lean Elab Tactic in
theorem sibling : True ∧ True := by
  constructor
  run_tac do
    for g in ← getGoals do g.setTag `equal
  cpp_inspect
    | cpp_replay_at [0] =>
      run_tac do
        let g ← getMainGoal
        for (h,d) in (← getMCtx).decls do
          if h != g && d.userName == `equal then h.assign (mkConst ``True.intro)
      exact True.intro
  · exact True.intro
  · exact True.intro

open Automatic in
theorem short {α : Type} (L : Ledger α) (p : Program) (xs : List α) (n : Nat)
    (e : Expr) (stop : Bool) :
    Right L p xs n stop e stop (boolean stop) xs 0 := by
  cpp_inspect
    | cpp_probe_at [] => apply Right.more
    | cpp_replay_at [] => exact Right.short

end Theseus.Tests.Inspect

#print axioms Theseus.Tests.Inspect.award
#print axioms Theseus.Tests.Inspect.branch
#print axioms Theseus.Tests.Inspect.short

open Theseus Framework Automatic in
theorem Theseus.Tests.Inspect.taken {α : Type} (L : Ledger α) (p : Program)
    (xs ys : List α) (n d : Nat) (e : Expr) (stop : Bool) (v : Value)
    (read : Expression L p xs n e v ys d) :
    Right L p xs n stop e (!stop) v ys d := by
  cpp_inspect
    | cpp_probe_at [] => exact Right.short
    | cpp_replay_at [] => apply Right.more
    | cpp_replay_at [0] => exact read

#print axioms Theseus.Tests.Inspect.taken

namespace Theseus.Tests.Inspect

theorem stale : True ∧ True := by
  fail_if_success
    cpp_inspect
      | cpp_replay_at [] => constructor
      | cpp_replay_at [0] => exact True.intro
      | cpp_replay_at [0] => exact True.intro
  exact ⟨True.intro,True.intro⟩

theorem unsupported (x : Nat) : x = x := by
  cpp_inspect
    | cpp_replay_at [] => cpp_vc_store
  rfl

#print axioms Theseus.Tests.Inspect.both
#print axioms Theseus.Tests.Inspect.dropped
#print axioms Theseus.Tests.Inspect.sibling
#print axioms Theseus.Tests.Inspect.stale
#print axioms Theseus.Tests.Inspect.unsupported

end Theseus.Tests.Inspect

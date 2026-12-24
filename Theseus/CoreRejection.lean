import Theseus.CoreExamples
import Theseus.Explore

/-! Two counterexamples to validating the ledger and the forest separately.
Only a cut with a mismatched roster proves the first two rejections. Exhaustion of
the reduction allowance, a failed replay or a fault cannot prove those. -/
namespace Theseus.CoreLife.Examples
open Ledger Repair Validator

private def mismatch (p : Program) : Nat → State → Book → Bool
  | 0, _, _ | _, .final _, _ => false
  | n + 1, .live k vs m, b =>
    let s := State.live k vs m
    if !Owned.rosters m b then Owned.forest m && valid b s
    else (step p s).any fun (_,t) => (update b s t).any (mismatch p n t)

private theorem all_checks {p : Program} {I : Point → Prop} {s t : State}
    {b c : Book} {v : List Event} (stable : Stable checks p I)
    (path : Walk p .all s v t) (label : I ⟨s,b⟩) (history : replay b v = some c) :
    site c t = true := by
  induction path generalizing b with
  | refl =>
    change some b = some c at history
    cases history
    exact (Bool.and_eq_true_iff.mp (stable _ label).1).1
  | cons st _ ih =>
    obtain ⟨⟨_,d⟩,edge,next⟩ := (stable _ label).2 _ st
    obtain ⟨_,move,eq⟩ := next_iff.mp edge
    dsimp at eq
    subst_vars
    rw [replay_append,show replay b _ = some d from move] at history
    exact ih next history

private theorem mismatch_rejects {p : Program} {n : Nat} {w : List Event} {s : State} {b : Book}
    (run : Walk p .all (initial p) w s) (past : replay empty w = some b)
    (bad : mismatch p n s b = true) : ¬Accepted p := by
  intro accepted
  induction n generalizing s b w with
  | zero => contradiction
  | succ n ih =>
    cases s with
    | final => contradiction
    | live k vs m =>
      dsimp only [mismatch] at bad
      split at bad
      · rename_i failed
        obtain ⟨I,entry,stable⟩ := accepted.code.stable
        have check := all_checks stable run entry past
        simp only [site,Bool.and_eq_true] at check
        simp [check.1.2] at failed
      · obtain ⟨⟨_,t⟩,st,nxt⟩ := (Option.any_eq_true _ _).mp bad
        obtain ⟨c,move,rest⟩ := (Option.any_eq_true _ _).mp nxt
        exact ih (run.trans (.single (step_sound st))) (b := c)
          (by rw [replay_append,past]; exact move) rest

def box (body : Stmt) : Program :=
  let ty := Ty.record "Box"
  let ctor : Func := ⟨"makeBox",[receiver "Box"],.void,body,false⟩
  let dtor : Func := ⟨"dropBox",[receiver "Box"],.void,.skip,true⟩
  let p := withBody [.decl ⟨"box",ty,false⟩ (.construct ⟨ty,.prvalue,""⟩ "makeBox" [])]
  {p with funcs := ctor :: dtor :: p.funcs,
          records := {name := "Box",fields := [⟨"inner",Repair.ty,false⟩],dtor := some "dropBox"} :: p.records}

def omitted := box .skip
def populated := Stmt.fieldInit ⟨"inner",ty,false⟩ init
def captured := box (.seq [populated,.block [.decl localX init]])

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem wrong_rosters :
    Accepted (box populated) ∧
    (screen omitted = true ∧ OutcomeOf omitted (.normal 0) ∧ ¬Accepted omitted) ∧
    (screen captured = true ∧ OutcomeOf captured (.normal 0) ∧ ¬Accepted captured) := by
  refine ⟨⟨by decide +kernel,ground_sound (n := 180) (by decide +kernel)⟩,?_,?_⟩
  all_goals
    refine ⟨by decide +kernel,initial_sound (fuel := 180) (by lifetime_eq),
      mismatch_rejects (n := 180) .refl (b := empty) rfl (by decide +kernel)⟩

/-- The left parameter sees 0 or 1. Only 1 executes the out-of-range
increment. Swapping braces for parentheses changes admission. -/
def orderSensitive (braces : Bool) : Program :=
  let high : Param := ⟨"high",.int,false⟩
  let add := Expr.unary num "++" true (.var {num with cat := .lvalue} high.id)
  let ctor : Func := ⟨"two",[receiver "X",⟨"a",.int,false⟩,⟨"b",.int,false⟩],.void,
    .branch (.cast num "LValueToRValue" (.var {num with cat := .lvalue} "a"))
      (.block [.decl high (.lit num 2147483647), .eval add]) .skip,false⟩
  let name := if braces then "{}two" else "two"
  let p := withBody [.decl i (.lit num 0),.decl localX (.construct obj name [inc,inc])]
  {p with funcs := ctor :: p.funcs}

theorem other_order :
    screen (orderSensitive false) = true ∧
    Reaches (orderSensitive false) .fixed (initial (orderSensitive false)) (.final (.normal 0)) ∧
    OutcomeOf (orderSensitive false) (.fault (.ub "i: signed integer overflow")) ∧
    ¬Accepted (orderSensitive false) ∧ Accepted (orderSensitive true) := by
  have fixed : run (orderSensitive false) 120 (initial (orderSensitive false)) =
      some (.normal 0) := by lifetime_eq
  obtain ⟨_,path,fin⟩ := run_sound (mode := .fixed) fixed
  cases fin
  have predicted : (explore (orderSensitive false) 240 120 2).outcomes =
      [.normal 0,.fault (.ub "i: signed integer overflow")] := by lifetime_eq
  have bad : OutcomeOf (orderSensitive false) (.fault (.ub "i: signed integer overflow")) :=
    explore_sound (nodes := 240) (fuel := 120) (arity := 2) (by rw [predicted]; exact .tail _ (.head _))
  refine ⟨by decide +kernel,path,bad,?_,by decide +kernel,
    ground_sound (n := 120) (by decide +kernel)⟩
  intro ok
  obtain ⟨_,actual,last⟩ := bad
  cases last
  exact ok.no_fault _ actual

end Theseus.CoreLife.Examples

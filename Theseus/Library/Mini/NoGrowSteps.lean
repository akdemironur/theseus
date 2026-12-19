import Theseus.Library.Mini.ReserveSyntax
import Theseus.Library.Mini.Observers
import Theseus.Library.Mini.NoGrowth
import Theseus.Logic.ManyRules

/-! The two distinct control transfers out of the imported reserve
methods. Requests at or below capacity cannot take the length-error
branch or make an allocation. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {s : Site} {q : State} {n : Int}
  {e : Expr} {yes : Stmt} {k : Code} {vs : Stack}

theorem no_branch (test : Eval p e m (boolean false) m) : Exec p (.branch e yes .skip) m m := by
  intro rest values
  refine To.step (u := .live (.eval e :: .choose e.info [.exec yes] [.exec .skip] :: rest)
    values m) rfl rfl ?_
  exact (test _ _).trans ((To.choose (b := false) rfl).trans (Exec.skip _ _))

theorem int_literal (pos : String) (h : Fits n) :
    Eval p (.lit (Source.info pos) n) m (.num n) m := by
  have converted : literal (Source.info pos) n = .num n := by
    change convert .int n = _
    have arithmetic := arithmetic_int h
    simp [Theseus.arithmetic] at arithmetic
    split at arithmetic <;> simp_all
  rw [← converted]
  exact Eval.lit

theorem length_ok (h : Ready m s q) (small : n ≤ limit)
    (pos literal raise arg id : String) :
    Exec p (Source.sizeCheck pos literal raise arg id)
      (localMem s (.val id n) m) (localMem s (.val id n) m) := by
  refine no_branch ?_
  have no : decide (n > 1048576) = false := decide_eq_false (Int.not_lt.mpr small)
  have test : Eval p (Source.countTest pos ">" id (.lit (Source.info literal) 1048576))
      (localMem s (.val id n) m) (boolean (n > 1048576)) (localMem s (.val id n) m) :=
    Eval.binary (x := n) (y := 1048576) (Method.val h.runtime)
      (int_literal _ (by unfold Fits; decide)) rfl rfl rfl rfl
  rw [no] at test
  exact test

private theorem jump_over (ss : List Stmt) (m : Memory) (k : Code) (values : Stack) :
    To p (.live (.jump .ret :: (ss.map Instr.exec ++ .leave :: k)) values m.enter)
      (.live (.jump .ret :: k) values m) := by
  have skip : unwind .ret (ss.map Instr.exec ++ .leave :: k) = .leave :: .jump .ret :: k := by
    induction ss with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine To.step (u := .live (.leave :: .jump .ret :: k) values m.enter) ?_ rfl (To.leave rfl)
  exact congrArg (fun code => [Theseus.State.live code values m.enter]) skip

variable (link : Header.Linked library p)
include link

theorem reserve_same (h : Ready m s q) (le : n ≤ q.cap) :
    Method.Observation p m s.loc reserveName (.val "d28" n) .unit := by
  intro i order stack vs k hd ordinary space
  let arg := Method.Arg.val "d28" n
  let mem := localMem s arg m
  have test : Eval p Source.copyTest mem (boolean (n > (q.cap : Int))) mem :=
    Eval.binary (x := n) (y := q.cap) (Method.val h.runtime)
      ((h.vector.inside (arg := arg) (by change "d28" ≠ "this"; decide)).loadCapacity _)
      rfl rfl rfl rfl
  have no : decide (n > (q.cap : Int)) = false := decide_eq_false (Int.not_lt.mpr le)
  rw [no] at test
  have small : n ≤ limit := by have := h.layout.legal.limit; omega
  refine (Method.enter_checked (arg := arg) (cls := cls) (code := .seq [.block Source.reserveBody])
    (result := .void) (barrier := false) rfl (Source.reserve_def link)
    (ordinary _ _) h.runtime space trivial h.layout.vector.direct.mostDerived
    (h.layout.vector.direct.checkCall (.inl rfl)) h.layout.vector.direct.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine (length_ok h small "122:9" "122:13" "122:22" "122:28" "d28" _ _).trans ?_
  refine (no_branch (yes := .block [.eval Source.copyCall]) test _ _).trans ((To.leave rfl).trans ?_)
  exact To.step (u := .live (.leave :: k) (.unit :: vs) (Method.frame cls s.loc arg m))
    rfl rfl Method.leave

theorem reserve_move_same (h : Ready m s q) (le : n ≤ q.cap) :
    Method.Observation p m s.loc reserveMoveName (.val "d29" n) .unit := by
  intro i order stack vs k hd ordinary space
  obtain ⟨ss,defn⟩ := Source.reserveMove_prefix link
  let arg := Method.Arg.val "d29" n
  let mem := localMem s arg m
  have test : Eval p Source.moveTest mem (boolean (n ≤ (q.cap : Int))) mem :=
    Eval.binary (x := n) (y := q.cap) (Method.val h.runtime)
      ((h.vector.inside (arg := arg) (by change "d29" ≠ "this"; decide)).loadCapacity _)
      rfl rfl rfl rfl
  rw [decide_eq_true le] at test
  have small : n ≤ limit := by have := h.layout.legal.limit; omega
  refine (Method.enter_checked (arg := arg) (cls := cls) (code := (Source.reserveMove ss).body)
    (result := .void) (barrier := false) rfl defn
    (ordinary _ _) h.runtime space trivial h.layout.vector.direct.mostDerived
    (h.layout.vector.direct.checkCall (.inl rfl)) h.layout.vector.direct.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine (length_ok h small "128:9" "128:13" "128:22" "128:28" "d29" _ _).trans ?_
  refine To.step (u := .live (.eval Source.moveTest :: .choose Source.moveTest.info
    [.exec (.block [.ret none])] [.exec .skip] ::
    (ss.map Instr.exec ++ .leave :: .endCall reserveMoveName .void :: k)) vs mem) rfl rfl ?_
  refine (test _ _).trans ((To.choose (b := true) rfl).trans (Arguments.block.trans ?_))
  refine To.step rfl rfl ((Arguments.jumpScope rfl).trans ?_)
  refine (jump_over ss (Method.frame cls s.loc arg m) (.endCall reserveMoveName .void :: k)
    (.unit :: vs)).trans ?_
  exact To.step (u := .live (.leave :: k) (.unit :: vs) (Method.frame cls s.loc arg m))
    rfl rfl Method.leave

theorem noGrowth : NoGrowth p concrete where
  copy := fun {_ _ n} _ le => lift_getter (arg := .val "d28" n) (fun h => reserve_same link h le)
  move := fun {_ _ n} _ le => lift_getter (arg := .val "d29" n) (fun h => reserve_move_same link h le)

end Theseus.Library.Mini

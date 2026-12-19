import Theseus.Library.Mini.ReserveFrame
import Theseus.Library.Mini.Reject

/-! Reserve and reserve_move share their excessive-length check,
regardless of the statements remaining in the function. -/
namespace Theseus.Library.Mini.Reserve
open Logic Logic.Indexed Iris Iris.BI Theseus.Library.Dynamic Dynamic.Rollback
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {s : Site} {q : State} {b : Budget} {n : Int}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} {γ : GName}

theorem short (link : Header.Linked library p) (move : Bool) (h : Ready m s q)
    (plan : PlanAt m q.plan b) (le : n ≤ q.cap)
    (hd : gather order stack = ([.ptr s.loc,.num n],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+2 ≤ 2^31) :
    Rule γ p (.live (.invoke i (if move then reserveMoveName else reserveName) order :: k) stack m)
      m (usingPlan concrete concretePlan γ s q b) k vs
      (unchanged concrete concretePlan γ m s q b) := by
  have after : Ready (Method.padded m 2) s q :=
    h.extend (fun _ lt => Object.holes_at lt 2) h.runtime
  have paid : PlanAt (Method.padded m 2) q.plan b := plan.padded
  refine Rule.lift (out := Method.padded m 2) (exit := .value .unit) (word := []) ?_ ?_
  · cases move
    · exact reserve_same link h le i order stack vs k hd ordinary room
    · exact reserve_move_same link h le i order stack vs k hd ordinary room
  unfold unchanged
  iintro H
  imod usingPlan.exchange h plan after paid (fun _ hit => .inl hit)
    (fun _ lt _ => Object.holes_at lt 2) $$ H with ⟨W,V⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl,after.layout,paid.layout⟩

private theorem raised (h : Ready m s q) (id name : String) (ss : List Stmt)
    (pos literal raise arg : String) (huge : n > limit)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false) (room : m.blocks.size+3 ≤ 2^31) :
    To p (.live (.exec (Source.sizeCheck pos literal raise arg id) ::
        (ss.map Instr.exec ++ .leave :: .endCall name .void :: k))
      vs (localMem s (.val id n) m))
      (.live (.propagate (Catch.object (m.blocks.size+2)) :: k) vs
        (install (Method.padded m 2) (errorBlock 73))) := by
  let mem := localMem s (.val id n) m
  let tmp := inner m s id n
  let ex := Catch.object (m.blocks.size+2)
  let rest := ss.map Instr.exec ++ .leave :: .endCall name .void :: k
  let stopped := install tmp (errorBlock 73)
  have test : Eval p (Source.countTest pos ">" id (.lit (Source.info literal) 1048576))
      mem (boolean (n > 1048576)) mem :=
    Eval.binary (x := n) (y := 1048576) (Method.val h.runtime)
      (int_literal _ (by unfold Fits; decide)) rfl rfl rfl rfl
  rw [decide_eq_true (show n > 1048576 from huge)] at test
  have guard : escapesCleanup ex rest = false := by
    unfold rest
    induction ss with
    | nil => exact safe _
    | cons _ _ ih => exact ih
  have search : nextUnwind ex rest = .cleanup [.leave] (.endCall name .void :: k) := by
    clear guard
    unfold rest
    induction ss with
    | nil => rfl
    | cons _ _ ih => exact ih
  have f := frame (id := id) (n := n) h
  have intact : Wrapper.Intact m tmp stopped :=
    ⟨rfl,fun j _ lt => by
      have small : j < tmp.blocks.size := by rw [show tmp.blocks.size = _ from f.size]; exact lt
      simp [stopped,install,Array.getElem?_push,Nat.ne_of_lt small]⟩
  obtain ⟨a,b,c,back⟩ := leaves intact
  have close : Wrapper.close m stopped = install (Method.padded m 2) (errorBlock 73) := by
    simp (disch := omega) [Wrapper.close,stopped,tmp,inner,install,Method.frame,Memory.enter,Method.Arg.attach,
      Method.padded,Object.holes,Array.setIfInBounds,Array.set_push]
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  refine (select test).trans (Arguments.block.trans ?_)
  let e := Expr.lit (Source.info arg) 73
  refine To.step (u := .live (.eval (.raise (Source.info raise .void) (some e)) ::
    .drop :: .leave :: rest) vs tmp) rfl rfl ?_
  refine (throw_int (k := .drop :: .leave :: rest) (code := 73) (int_literal arg (by unfold Fits; decide)) rfl f.runtime f.size
    (by omega) guard).trans ?_
  rw [← close,← back]
  exact (Arguments.propagate (rest := rest) rfl a).trans
    ((Arguments.propagate search b).trans (Arguments.propagate rfl c))

theorem excessive (link : Header.Linked library p) (move : Bool) (h : Ready m s q)
    (plan : PlanAt m q.plan b) (huge : n > limit)
    (hd : gather order stack = ([.ptr s.loc,.num n],vs)) (ordinary : Object.Ordinary k)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false) (room : m.blocks.size+3 ≤ 2^31) :
    Rule γ p (.live (.invoke i (if move then reserveMoveName else reserveName) order :: k) stack m)
      m (usingPlan concrete concretePlan γ s q b) k vs
      (rejected concrete concretePlan γ m s q b 2 73) := by
  refine reject_unchanged h plan ?_
  cases move
  · refine (Method.enter_checked (arg := .val "d28" n) (cls := cls)
      (code := .seq [.block Source.reserveBody]) (result := .void) (barrier := false)
      rfl (Source.reserve_def link) (ordinary _ _) h.runtime (by change m.blocks.size+2 ≤ _; omega)
      trivial h.layout.vector.direct.mostDerived (h.layout.vector.direct.checkCall (.inl rfl))
      h.layout.vector.direct.recordName hd).trans ?_
    exact Arguments.seq.trans (Arguments.block.trans
      (raised h "d28" reserveName [Stmt.branch Source.copyTest (.block [.eval Source.copyCall]) .skip]
        "122:9" "122:13" "122:22" "122:28" huge safe room))
  · obtain ⟨ss,defn⟩ := Source.reserveMove_prefix link
    refine (Method.enter_checked (arg := .val "d29" n) (cls := cls)
      (code := (Source.reserveMove ss).body) (result := .void) (barrier := false)
      rfl defn (ordinary _ _) h.runtime (by change m.blocks.size+2 ≤ _; omega)
      trivial h.layout.vector.direct.mostDerived (h.layout.vector.direct.checkCall (.inl rfl))
      h.layout.vector.direct.recordName hd).trans ?_
    exact Arguments.seq.trans (Arguments.block.trans
      (raised h "d29" reserveMoveName (Stmt.branch Source.moveTest (.block [.ret none]) .skip :: ss)
        "128:9" "128:13" "128:22" "128:28" huge safe room))

end Theseus.Library.Mini.Reserve

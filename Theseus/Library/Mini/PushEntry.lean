import Theseus.Library.Mini.PushSyntax
import Theseus.Library.Mini.PushAPI
import Theseus.Library.Mini.NoGrowSteps
import Theseus.Library.Mini.AppendRules
import Theseus.Library.Comparison

/-! Enter the public method, compare plans by object identity, and
choose between the append and growth branches. -/
namespace Theseus.Library.Mini.Push
open Logic Logic.Indexed

def arg (x : Item) := Method.Arg.record "d26" trackedCls x.loc
abbrev body (m : Memory) (s : Site) (x : Item) := localMem s (arg x) m
def tail (k : Code) : Code := .leave :: .endCall pushName .void :: k
def slow (k : Code) := Source.pushSlow.map Instr.exec ++ tail k
def fast (k : Code) := Instr.drop :: .exec (.ret none) :: .leave :: slow k

variable {m : Memory} {s : Site} {q : State} {x : Item} {b : Budget} {r : Plan}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}

theorem size : (body m s x).blocks.size = m.blocks.size+1 := by
  simp [body,localMem,Method.frame,Method.Arg.attach,arg,Memory.enter]

theorem inside (h : Ready m s q) : Inside (body m s x) s q :=
  h.vector.inside (arg := arg x) (by change "d26" ≠ "this"; decide)

theorem source (borrow : Tracked.Members m r x) (s : Site) : Tracked.Members (body m s x) r x :=
  borrow.transport (fun _ _ lt => Method.prior lt) (Method.runtime borrow.plan.runtime)

theorem plan_root (live : PlanLayout m r) (s : Site) (x : Item) :
    Root (body m s x) r.root planTy :=
  ⟨_,(Method.prior (Array.getElem?_eq_some_iff.mp live.direct.present).choose).trans live.direct.present,
    rfl,rfl,rfl,Nat.zero_lt_one⟩

theorem check (link : Header.Linked library p) (h : Ready m s q)
    (borrow : Tracked.Members m r x) (plan : PlanLayout m r)
    (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live (.exec (if r.root != q.plan.root then Source.pushThrow "109:25" "109:31" 74 else .skip) ::
        .exec Source.pushFast :: slow k) vs (body m s x)) := by
  have d := h.layout.vector.direct
  obtain ⟨_,root,_⟩ := borrow.root
  refine (Method.enter (arg := arg x) (code := Source.push.body) (cls := cls) (result := .void)
    rfl (Source.push_def link) ordinary h.runtime room ⟨_,root.element⟩
    d.mostDerived (d.checkCall (.inl rfl)) d.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  have test : Eval p Source.pushMismatch (body m s x) (boolean (r.root != q.plan.root)) (body m s x) :=
    (plan_root plan s x).eval_ne (plan_root h.layout.plan s x) rfl (fun _ _ => rfl)
      ((source borrow s).read_plan (id := "d26") (s := "109:9") rfl)
      ((inside h).loadPlan "109:19")
  exact select test

theorem enter (link : Header.Linked library p) (h : Ready m s q)
    (borrow : Tracked.Members m q.plan x) (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live (.exec (if decide ((q.size : Int) < q.cap) then
        Stmt.block [.eval Source.pushAppend,.ret none] else .skip) :: slow k) vs (body m s x)) := by
  have start := check (i := i) link h borrow h.layout.plan hd ordinary room
  rw [bne_self_eq_false] at start
  have here := inside (x := x) h
  have test : Eval p Source.pushSpace (body m s x) (boolean ((q.size : Int) < q.cap)) (body m s x) :=
    Eval.binary (x := q.size) (y := q.cap) (here.loadCount _) (here.loadCapacity _) rfl rfl rfl rfl
  exact start.trans ((Exec.skip _ _).trans (select test))

theorem full (link : Header.Linked library p) (h : Ready m s q)
    (borrow : Tracked.Members m q.plan x) (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size+1 ≤ 2^31) (no : ¬q.size < q.cap) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live (.exec (if (q.size : Int) == limit then Source.pushThrow "114:23" "114:29" 73 else .skip) ::
        (Source.pushGrowth.map Instr.exec ++ tail k)) vs (body m s x)) := by
  have start := enter (i := i) link h borrow hd ordinary room
  rw [decide_eq_false (show ¬(q.size : Int) < q.cap by omega)] at start
  have test : Eval p Source.pushLimit (body m s x) (boolean ((q.size : Int) == limit)) (body m s x) :=
    Eval.binary (x := q.size) (y := limit) ((inside h).loadCount _)
      (int_literal _ (by unfold Fits limit; decide)) rfl rfl rfl rfl
  exact start.trans ((Exec.skip _ _).trans (select test))

end Theseus.Library.Mini.Push

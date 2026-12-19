import LifetimeState
import LifetimeRollback
import Theseus.Framework.Branches
import Theseus.Framework.GuardedMethod

noncomputable section
namespace Transfer.Lifetime
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField

abbrev input := action.argument

def proposal := match action.fn.body with
  | .seq [.block (.seq [.decl a _] :: _)] => a.id
  | _ => ""

abbrev activation (m : Memory) (a : Item) (x : Int) :=
  Fresh.base m shape.name (site a).loc input x

def beforeEnd (m : Memory) (a : Item) (x : Int) :=
  if a.model.isNone then Fresh.memory (activation (putPtr m a (some x)) a x) proposal x
  else Trial.rejected (activation (putPtr m a none) a x) proposal

def post (m : Memory) (a : Item) (x : Int) :=
  if a.model.isNone then install m a (some x) else install m a none

variable {p : Program} {m out : Memory} {a : Item} {x : Int} {e : Expr}
    {i : Info} {yes no : Stmt} {hit : Bool} {k : Code} {vs : Stack}

theorem choose (tested : Eval p e m (boolean hit) m)
    (next : Exec p (if hit then yes else no) m out) :
    Exec p (.branch e yes no) m out :=
  fun _ _ => (Branch.select tested).trans (next _ _)

theorem braced {xs : List Stmt} (run : Flow p xs m.enter out.enter) :
    Exec p (.block xs) m out :=
  Flow.block run (fun _ _ => Arguments.leave rfl)

theorem activationSize (m : Memory) (a : Item) (x : Int) :
    (activation m a x).blocks.size = m.blocks.size + 2 := MemberSlot.frameSize _ _ _ _

abbrev AtField (m : Memory) (a : Item) :=
  MemberSlot m (site a).loc (site a).field shape.name held.id
    ((site a).header .live) (elem a) 0 (.ptr .int) (ptr a)

theorem liftField (h : AtField m a) (x : Int) : AtField (activation m a x) a :=
  Fresh.keep h

theorem trialSelf (h : AtField m a) (x : Int) :
    Fresh.Receiver (activation m a x) shape.name (site a).loc := by
  have nz := (Array.getElem?_eq_some_iff.mp h.direct.present).choose
  exact Fresh.Receiver.base (m := m) (input := input) (x := x)
    (by omega) h.direct.runtime (of_decide_eq_true rfl)

theorem removeOld (h : Ready m a)
    (read : Eval p e (Fresh.memory (activation m a x) proposal x).enter
      (.ptr (baseAddress (point a))) (Fresh.memory (activation m a x) proposal x).enter) :
    Exec p (.eval (.deleteObj i false e)) (Fresh.memory (activation m a x) proposal x).enter
      (Fresh.memory (activation (dropped m (point a)) a x) proposal x).enter := by
  have own : Disposable (activation m a x) false .int 1 (point a) :=
    h.lease.transport (fun _ _ lt => Library.Method.prior lt)
  unfold activation
  rw [← Fresh.dropBase h.lease]
  exact Trial.releaseOld own read

theorem receive (h : Ready m a) (x : Int) :
    activation (putPtr m a (some x)) a x =
    put (activation (dropped m (point a)) a x) (site a).field (elem a)
      (.ptr (Fresh.fresh (activation (dropped m (point a)) a x))) := by
  have val : ptr (changeTo m a (some x)) =
      .ptr (Fresh.fresh (activation (dropped m (point a)) a x)) := by
    simp [ptr,changeTo,point,baseAddress,Fresh.fresh,activationSize,dropped_size]
  unfold putPtr activation
  rw [← Fresh.writeBase h.stale.cell,val]

theorem clearField (h : Ready m a) (x : Int) :
    activation (putPtr m a none) a x =
    put (activation (dropped m (point a)) a x) (site a).field (elem a) (.ptr .null) :=
  (Fresh.writeBase (cls := shape.name) (a := (site a).loc) (input := input) (x := x)
    (w := .ptr .null) h.stale.cell).symm

theorem finishCall (idle : m.actions = []) (leaves : m.leave = out) :
    To p (.live (.endCall request.name .void :: k) vs m) (.live k (.unit :: vs) out) := by
  subst out
  exact To.step (u := .live (.leave :: k) (.unit :: vs) m) rfl rfl (To.leave idle)

theorem finish (m : Memory) (a : Item) (x : Int) :
    To p (.live (.leave :: .endCall request.name .void :: k) vs (beforeEnd m a x))
      (.live k (.unit :: vs) (post m a x)) := by
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  unfold beforeEnd post
  split
  · have idle : (Fresh.pushed (padded (activation (putPtr m a (some x)) a x) 1) x).actions = [] := by
      simp [Memory.actions,Fresh.pushed,Dynamic.install,padded,activation,Fresh.base,frame,scope,empty]
    exact Fresh.endLocal.trans (finishCall idle Fresh.finish)
  · have idle : (padded (activation (putPtr m a none) a x) 2).actions = [] := by
      simp [Memory.actions,padded,activation,Fresh.base,frame,scope,empty]
    exact Trial.endLocal.trans (finishCall idle Trial.finish)

theorem Ready.afterCall (h : Ready m a) (x : Int) :
    Update m a (post m a x) {a with model := request.update m.blocks.size a.model x}
      (request.cost a.model x) := by
  simp only [post,request]
  split
  · exact h.update (some x)
  · exact h.update none

end Transfer.Lifetime

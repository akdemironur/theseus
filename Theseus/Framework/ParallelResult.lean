import Theseus.Framework.Scheduled
import Theseus.Library.Concurrent.Recovery

/-! Consequences of verification for *every* finite path. The suffix
cut is reachable even when a final state has already erased its memory. -/
noncomputable section
namespace Theseus.Framework.Scoped
open Logic Logic.Indexed Library.Concurrent Iris Iris.BI
local bi (IProp CppGF)

variable {O : Type} {d : Layout O} {n : Int} {f : Int → Int} {p : Program}
  {Q : Log O Int → Int → Prop} {h : Log O Int} {es : List Race.Event}
  {u : State} {o : Outcome} {s : Pool O Int}

theorem progress (good : Verified p (d.source n) (model f n) (resources d.id) Q)
    (path : Path p (d.source n) (.boot (initial p)) (.running s)) :
    Enabled p (d.source n) s ∧ s.log.filterMap committed <+: future f d.count n := by
  obtain ⟨⟨x,tr,_⟩,enabled,_⟩ := good.prefix path
  exact ⟨enabled,_,(linear tr).2⟩

theorem afterJoins (good : Verified p (d.source n) (model f n) (resources d.id) Q)
    (path : Path p (d.source n) (.boot (initial p)) (.finish h es u)) :
    h.filterMap committed = future f d.count n := by
  obtain ⟨ws,x,tr,done⟩ := good.joined path
  exact (joined tr done).2

/-- A completed execution must have crossed any all-choices segment. -/
theorem cross {t : State} {w : List RollbackTrace.Event}
    (seg : Segment p u t w) (run : Reaches p .all u (.final o)) :
    Reaches p .all u t ∧ Reaches p .all t (.final o) := by
  induction seg with
  | refl => exact ⟨.refl,run⟩
  | next _ _ ih =>
    cases run with
    | cons step rest =>
      have cut := ih _ step rest
      exact ⟨.cons step cut.1,cut.2⟩

def Released (p : Program) (d : Layout O) (n : Int) (f : Int → Int)
    (h : Log O Int) (es : List Race.Event) (u : State) :=
  ∃ m,
    Path p (d.source n) (.boot (initial p)) (.finish h es ((d.source n).finish m)) ∧
    Reaches p .all ((d.source n).finish m) u ∧ h.filterMap committed = future f d.count n ∧
    To p ((d.source n).finish m) (.live returning [.num (iterate f d.count n)] m.leave) ∧
    Empty m.leave ∧ m.leave.scopes = [{}]

theorem release (good : Verified p (d.source n) (model f n) (resources d.id) Q)
    (path : Path p (d.source n) (.boot (initial p)) (.finish h es u)) :
    Released p d n f h es u := by
  apply pure_soundness (PROP := Assertion)
  refine (show iprop(⊢ |==> ⌜Released p d n f h es u⌝) from ?_).trans bupd_elim
  have recovered := good.recover path
  simp only [Returned] at recovered
  imod recovered with ⟨%γ,%m,%ws,%x,%facts,H⟩
  obtain ⟨start,run,tr,done,_⟩ := facts
  have ⟨eq,history⟩ := joined tr done
  imod cleanup (d:=d) (n:=n) (p:=p) $$ H with ⟨%finish,-⟩
  imodintro
  ipureintro
  subst x
  exact ⟨m,start,run,history,finish⟩

def Retired (p : Program) (c : Library.Concurrent.Source O Int)
    (h : Log O Int) (es : List Race.Event) (o : Outcome) (z : Int) :=
  o = .normal z ∧ ∃ m, Empty m ∧ m.scopes = [{}] ∧
    Path p c (.boot (initial p)) (.finish h es (.live returning [.num z] m)) ∧
    Reaches p .all (.live returning [.num z] m) (.final o)

theorem teardown (good : Verified p (d.source n) (model f n) (resources d.id) Q)
    (path : Path p (d.source n) (.boot (initial p)) (.finish h es (.final o))) :
    Retired p (d.source n) h es o (iterate f d.count n) := by
  obtain ⟨m,start,run,_,segment,empty,scopes⟩ := release good path
  have ⟨part,tail⟩ := cross segment run
  have none : m.leave.actions = [] := by
    simp [Memory.actions,scopes,Memory.interleaveExits]
  refine ⟨?_,m.leave,empty,scopes,start.tail part,tail⟩
  have last := (cross (Arguments.mainReturn none) tail).2
  cases last with
  | refl => rfl
  | cons step => cases step

structure Guarantees (p : Program) (c : Library.Concurrent.Source O Int)
    (a : Model O Int Int) (Q : Log O Int → Int → Prop)
    (observed : List Int) (result : Int) : Prop where
  safety : ∀ {b}, Path p c (.boot (initial p)) b → Safe p c a Q b ∧ ¬Race.DataRace b.events
  progress : ∀ {s}, Path p c (.boot (initial p)) (.running s) →
    Enabled p c s ∧ s.log.filterMap committed <+: observed
  afterJoins : ∀ {h es u}, Path p c (.boot (initial p)) (.finish h es u) →
    h.filterMap committed = observed
  teardown : ∀ {h es o}, Path p c (.boot (initial p)) (.finish h es (.final o)) →
    Retired p c h es o result

theorem guarantees (good : Verified p (d.source n) (model f n) (resources d.id) Q) :
    Guarantees p (d.source n) (model f n) Q (future f d.count n) (iterate f d.count n) :=
  ⟨good.adequacy,progress good,afterJoins good,teardown good⟩

def Checked.Guarantees {b : ABI} (w : Checked p b) (f : Int → Int)
    (observed : List Int) (result : Int) :=
  Scoped.Guarantees p w.config (model f w.plan.start) (fun _ z => z = result) observed result

theorem Checked.guarantees {b : ABI} {w : Checked p b} {z : Int} {obs : List Int}
    (good : w.Correct f (· = z))
    (steps : future f (w.plan.layout b).count w.plan.start = obs)
    (result : iterate f (w.plan.layout b).count w.plan.start = z) :
    w.Guarantees f obs z := by
  have done := Scoped.guarantees (d:=w.plan.layout b) (n:=w.plan.start) (f:=f)
    (Q:=fun _ x => x = z) good
  rw [steps,result] at done
  exact done

end Theseus.Framework.Scoped

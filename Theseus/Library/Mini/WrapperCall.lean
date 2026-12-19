import Theseus.Logic.WordSegment
import Theseus.Library.Mini.Wrapper
import Theseus.Library.Mini.GrowConsequences
import Theseus.Library.ThreeArguments

/-! Compose the outer method's control transfer with the private call,
including permutations of its three actual arguments. -/
namespace Theseus.Library.Mini.Wrapper
open Logic Logic.Indexed Iris

structure Cleanup (p : Program) (m inner : Memory) (rest k : Code) (vs : Stack) : Prop where
  normal : ∀ {out}, Intact m inner out → To p (.live (.drop :: rest) (.unit :: vs) out)
    (.live k (.unit :: vs) (close m out))
  unwind : ∀ {out ex}, Intact m inner out → To p (.live (.propagate ex :: .drop :: rest) vs out)
    (.live (.propagate ex :: k) vs (close m out))

variable {p : Program} {start : Theseus.State} {m inner : Memory} {s : Site} {q : State}
  {n : Nat} {last : Option Item} {b : Budget} {k rest : Code} {vs : Stack}
  {i : Info} {a x y : Expr} {γ : GName}

theorem Frame.input (f : Frame m inner) (src : Grow.Input Tracked.Members m s q last) :
    Grow.Input Tracked.Members inner s q last := by
  cases last with
  | none => trivial
  | some item =>
    rcases src with borrowed|⟨mem,fit,no⟩
    · exact .inl borrowed
    · exact .inr ⟨mem.transport (fun _ _ => f.prior _) f.runtime,fit,no⟩

theorem call (link : Header.Linked library p) (h : Ready m s q)
    (plan : PlanAt m q.plan b) (legal : b.Legal) (guarded : m.blocks[0]? = some none)
    (src : Grow.Input Tracked.Members m s q last) (pos : 0 < n) (le : n ≤ limit)
    (space : Grow.count q last ≤ n) (room : m.blocks.size+9*q.size+26 ≤ 2^31)
    (f : Frame m inner)
    (prepare : To p start (.live (.eval (.call i growName [a,x,y]) :: .drop :: rest) vs inner))
    (self : Eval p a inner (.ptr s.loc) inner)
    (cap : Eval p x inner (.num n) inner) (ptr : Eval p y inner (.ptr (Grow.arg last)) inner)
    (ordinary : Object.Ordinary (.drop :: rest))
    (safe : ∀ j, escapesCleanup (Catch.object j) (.drop :: rest) = false)
    (exit : Cleanup p m inner rest k vs) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b)
      k vs (Grow.post concrete concretePlan γ m s q b n last 2) := by
  have ready := h.extend f.prior f.runtime
  have budget := plan.transport (fun _ _ => f.prior _) f.runtime
  have guard := (f.prior _ (Array.getElem?_eq_some_iff.mp guarded).choose).trans guarded
  have hd : gather [0,1,2] (.ptr (Grow.arg last) :: .num n :: .ptr s.loc :: vs) =
      ([.ptr s.loc,.num n,.ptr (Grow.arg last)],vs) := rfl
  have sz := f.size
  have completed (items) : Grow.completedEvents inner items =
      Grow.completedEvents (Method.padded m 2) items := by
    simp only [Grow.completedEvents,sz,Method.padded,Object.holes_size]
  have events (items) : Grow.events inner items = Grow.events (Method.padded m 2) items := by
    simp only [Grow.events,sz,Method.padded,Object.holes_size]
  rcases Grow.run (i := i) link ready budget legal guard (f.input src) pos le space hd ordinary safe
    (by omega) with ⟨zero,out,path,step,old,same⟩|⟨ok,success|failure⟩
  · obtain ⟨intact,step',old'⟩ := f.rollback h step old
    have run := (prepare.trans (Segment.call3 path (by intro eq; cases eq) self cap ptr)).follow
      (exit.unwind intact)
    rw [sz] at run step'
    exact Grow.table_rule h plan zero run step' old' (close_plan h same)
  · obtain ⟨v,out,paid,steps,len,vals,capacity,path,step,next,charge,_⟩ := success
    obtain ⟨intact,step',next'⟩ := f.success h step next
    have run := (prepare.trans (Segment.call3 path (by intro eq; cases eq) self cap ptr)).follow
      (exit.normal intact)
    rw [completed] at run
    exact Grow.normal_rule h plan ok steps len vals capacity run step' next' (close_plan h charge)
  · obtain ⟨v,out,paid,final,d,code,lt,values,steps,stop,path,step,old,charge,once,dead⟩ := failure
    obtain ⟨intact,step',old'⟩ := f.rollback h step old
    have run := (prepare.trans (Segment.call3 path (by intro eq; cases eq) self cap ptr)).follow
      (exit.unwind intact)
    rw [sz] at run step' dead
    rw [events] at run once
    exact Grow.failure_rule h plan ok lt values steps stop run step' old' (close_plan h charge)
      once (fun j hit => close_preserves (dead j hit))

end Theseus.Library.Mini.Wrapper

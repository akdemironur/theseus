import CompositionExamples
import CompositionWitness

/-! Refutations use the independent fixed execution to rule out an
    incorrect universal certificate. No failed tactic counts as a proof. -/
namespace Composition.Controls
open Theseus Logic Framework RollbackTrace Framework.LifetimeComposition
open Library.Recovery Composition.Reachable

private def entered : Event → Option Ticket
  | .adopted _ => none
  | .entered t => some t

private theorem project (xs : List Ticket) :
    (Failure.word xs).filterMap entered = xs := by
  have a (ys : List Ticket) : (ys.map Event.adopted).filterMap entered = [] := by
    induction ys <;> simp [*,entered]
  have e (ys : List Ticket) : (ys.map Event.entered).filterMap entered = ys := by
    induction ys <;> simp [*,entered]
  rw [Failure.word,List.filterMap_append,a,e,List.nil_append]

private theorem required {p : Program} {w : Word} {n : Int} {goal : Failure.Expect}
    {z : Int} {idle : List Addr} (proof : Certified p goal z idle)
    (run : Walk p .all (initial p) w (.final (.normal n))) :
    (w.filterMap entered).map Ticket.dtor = Failure.names p goal.entered ∧ n = goal.answer := by
  obtain ⟨xs,_,order,rfl,answer,_⟩ := proof.complete run
  rw [project]
  exact ⟨order.called,Outcome.normal.inj answer⟩

theorem omitted : ¬ Certified body ⟨["Inner"],["NestedPair"],31,24⟩ 7 [] := by
  intro proof
  have bad : [inner.dtor,outer.dtor] = [inner.dtor] := (required proof bodyRun).1
  cases bad

theorem swapped : ¬ Certified body ⟨["Outer","Inner"],["NestedPair"],31,24⟩ 7 [] := by
  intro proof
  have bad : [inner.dtor,outer.dtor] = [outer.dtor,inner.dtor] := (required proof bodyRun).1
  exact (by decide : inner.dtor ≠ outer.dtor) (List.cons.inj bad).1

theorem failedParent : ¬ Certified child
    ⟨["Reset","Batch"],["Refuse","Batch"],40,42⟩ 2 [⟨5,0⟩] := by
  intro proof
  have bad : [reset.dtor] = [reset.dtor,"_ZN5BatchD1Ev"] := (required proof childRun).1
  cases bad

theorem unstarted : ¬ Certified child
    ⟨["Reset","Reset"],["Refuse","Batch"],40,42⟩ 2 [⟨5,0⟩] := by
  intro proof
  have bad : [reset.dtor] = [reset.dtor,reset.dtor] := (required proof childRun).1
  cases bad

theorem wrongRegistration : ¬ Certified child
    ⟨["Reset"],["Refuse","Batch"],40,42⟩ 2 [reset.addr] := by
  intro proof
  obtain ⟨_,_,_,_,_,_,excluded⟩ := proof.complete childRun
  exact (excluded reset (List.mem_append_right _ (.head _))).1 (.tail _ (.head _))

theorem wrongHandlerResult : ¬ Certified body ⟨["Inner","Outer"],["NestedPair"],31,25⟩ 7 [] := by
  intro proof
  exact (by decide : (24 : Int) ≠ 25) (required proof bodyRun).2

variable {p : Program} {x : Ticket} {m out alt : Memory} {xs : List Ticket}

theorem repeated : ¬ Sweep p (x :: x :: xs) m out := by
  intro proof
  exact (List.nodup_cons.mp proof.once.1).1 (.head _)

theorem stale (valid : Leaf p x m out) :
    ¬ Leaf p { x with generation := x.generation + 1 } m alt := by
  intro falseCall
  obtain ⟨_,here,_,_,gen,_⟩ := valid.eligible
  obtain ⟨_,there,_,_,other,_⟩ := falseCall.eligible
  change m.blocks[x.addr.block]? = _ at there
  rw [here] at there
  cases there
  simp [gen] at other

theorem wrongDtor {d : String} (different : d ≠ x.dtor) (valid : Leaf p x m out) :
    ¬ Leaf p { x with dtor := d } m alt := by
  intro falseCall
  obtain ⟨_,here,_,_,_,name,_⟩ := valid.eligible
  obtain ⟨_,there,_,_,_,other,_⟩ := falseCall.eligible
  change m.blocks[x.addr.block]? = _ at there
  rw [here] at there
  cases there
  exact different (Option.some.inj (other.symm.trans name))

theorem lostOwner {o : Outside} {n : Nat} {b : Block} (keep : Retained o m out)
    (held : o.protects n) (present : m.blocks[n]? = some (some b)) :
    out.blocks[n]? ≠ some none := by
  rw [keep.slots n held,present]
  intro impossible
  cases impossible

theorem missingRelease {lost : List Ticket} {idle : List Addr} {b : Block}
    (present : out.blocks[x.addr.block]? = some (some b)) :
    ¬ Released out (x :: xs) lost idle := by
  intro done
  have gone := done x.addr (.head _)
  rw [present] at gone
  cases gone

/-- The old value is inaccessible both in the gap and after a failed
    placement, despite exact preservation of the address. -/
theorem failedPlacement {a : Addr} {id : String} (v : Value)
    (reserve : m.changeScalar id .reuse = .ok (out,a)) :
    ∃ dead, out.cancelPlacement id a = .ok dead ∧
      out.load (.loc a) ≠ .ok v ∧ dead.address (.loc a) = .ok (.ptr a) ∧
      dead.load (.loc a) ≠ .ok v ∧ dead.liveScalar? id = none := by
  obtain ⟨dead,abort⟩ := Memory.reuse_cancelPlacement reserve
  obtain ⟨gone,addr,load,_⟩ := Memory.cancelPlacement_gap abort v
  refine ⟨dead,abort,?_,addr,?_,gone⟩
  · rw [(Memory.changeScalar_gap reserve v).2.2.1]
    intro bad
    cases bad
  · rw [load]
    intro bad
    cases bad

#print axioms omitted
#print axioms swapped
#print axioms wrongRegistration
#print axioms failedParent
#print axioms unstarted
#print axioms wrongHandlerResult
#print axioms repeated
#print axioms stale
#print axioms wrongDtor
#print axioms lostOwner
#print axioms missingRelease
#print axioms Certified.verified
#print axioms Certified.complete
#print axioms splitScope
#print axioms renewal
#print axioms cancel
#print axioms Ordered.retirement
#print axioms failedPlacement

end Composition.Controls

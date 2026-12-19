import Theseus.Library.Concurrent.FifoResults
import Theseus.Library.Concurrent.FifoWitnessControl

namespace Theseus.Library.Concurrent.FIFO

variable {p : Program} {cfg : Setup.Config} {ops : Bool → List Op}
    {V : Queue.View} {b : Machine Op Answer} {h : Log Op Answer}
    {es : List Race.Event} {u : State}

/-- Vary both scripts and the representation, including empty scripts. -/
example (sourceMatch : Entry p cfg ops) (ok : Setup.Valid cfg)
    (eligibleOps : ∀ t op, op ∈ ops t → valid op)
    (room : cfg.cost + 2 * remaining (source cfg ops).workers + 1 ≤ 2^31)
    (spec : Queue.CertifiedSpec p V)
    (path : Path p (source cfg ops) (.boot (initial p)) b) :
    Refines cfg.n b.log ∧ ¬Race.DataRace b.events := by
  have ready := verify sourceMatch ok eligibleOps room spec
  exact ⟨refinement ready path,(ready.adequacy path).2⟩

example (path : Path program parallel (.boot (initial program)) (.finish h es u)) :
    h.filterMap (callFor true) = [.pop,.push 20] :=
  Option.some.inj (((finished path).1 true).symm.trans (entry.extracts true))

example : Refines 1 Witness.delayedLog := by
  obtain ⟨_,path⟩ := Witness.delayed
  exact linearizable path

example (path : Path program parallel (.boot (initial program)) b) :
    ∃ xs, History.Linearizes 1 (History.visible (project b.log)) [] xs :=
  (linearizable path).visible

example (n : Int) :
    ¬ Verified program parallel (model 1) (resources Setup.parallel Queue.concrete)
      (fun _ z => z = n) := reject_deterministic _ n

example : ¬∃ h es, Path program parallel (.boot (initial program))
    (.finish h es (.final (.normal 2))) := by
  simp only [exactResult,Outcome.normal.injEq]
  decide

example (xs : List Int) : ¬History.Linearizes 1 Witness.changed [] xs :=
  Witness.reject_changed xs

example {o : Outcome} (path : Path program parallel (.boot (initial program))
    (.finish h es (.final o))) :
    ∃ m z, Path program parallel (.boot (initial program))
        (.finish h es (.live Setup.last [.num z] m)) ∧
      ¬ ∃ j : Nat, ∃ b : Block, m.blocks[j]? = some (some b) := by
  obtain ⟨m,z,empty,_,_,reach,_⟩ := clean path
  refine ⟨m,z,reach,?_⟩
  rintro ⟨j,b,occupied⟩
  exact empty.1 j b occupied

#print axioms Verified.recover
#print axioms clean
#print axioms verify
#print axioms Entry.afterJoins
#print axioms verified
#print axioms linearizable
#print axioms exactResult
#print axioms reject_deterministic

end Theseus.Library.Concurrent.FIFO

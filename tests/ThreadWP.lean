import Theseus.Library.Concurrent.Adequacy
import Theseus.Library.Concurrent.Exclusive
import Theseus.Library.Concurrent.CellLink
import Theseus.Library.Concurrent.CellWitness

/-! A concrete overlapping execution witnesses both the attainable
postcondition and the impossibility of a protocol allowing lost updates. -/
namespace Theseus.Library.Concurrent
open Logic Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Source O A} {d : Model O A X}
  {r : Resources X} {γ : GName} {s u : Pool O A} {Q : Log O A → Int → Prop}

example : Invariant p c d r γ s ∗ Invariant p c d r γ u ⊢ False := Invariant.exclusive

example (proof : Verified p c d r Q)
    (path : Path p c (.boot (initial p)) (.running s)) :
    Enabled p c s ∧ ¬Race.DataRace s.events :=
  ⟨(proof.prefix path).2.1,(proof.adequacy path).2⟩

example {h es code} (proof : Verified p c d r Q) :
    ¬Path p c (.boot (initial p)) (.finish h es (.final (.terminated code))) :=
  fun path => (proof.adequacy path).1.2

example {h es fault} (proof : Verified p c d r Q) :
    ¬Path p c (.boot (initial p)) (.finish h es (.final (.fault fault))) :=
  fun path => (proof.adequacy path).1.2

namespace Cell

example (first : Bool) :
    ∃ es, Path program config (.boot (initial program))
      (.finish (Witness.expected first) es (.final (.normal 2))) ∧ ¬Race.DataRace es := by
  obtain ⟨es,exec⟩ := Witness.reaches first
  exact ⟨es,exec,(verified.adequacy exec).2⟩

example : ¬Verified program config (model 0) resources (fun _ z => z = 1) := by
  intro wrong
  obtain ⟨_,path⟩ := Witness.reaches true
  exact (by decide : (2 : Int) ≠ 1) (wrong.outcome path)

end Cell

#print axioms Invariant.exclusive
#print axioms Invariant.step
#print axioms Invariant.progress
#print axioms Invariant.join
#print axioms Verified.wp
#print axioms Verified.adequacy
#print axioms Verified.outcome

end Theseus.Library.Concurrent

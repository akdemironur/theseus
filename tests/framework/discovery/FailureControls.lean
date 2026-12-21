import Theseus.Framework.DiscoverFailure

/-! Small checks of the affine model interface only. No operational
or source-level consequence is claimed for these inputs. -/
namespace Theseus.Tests.FailureControls
open Framework.Buffer.Discovery Framework.Buffer.Mutable.Flow
open Linear Failure

private def path : Path :=
  ⟨[], [("j",.op "+" (.var "j") (.lit 2))], []⟩
private def s := Space.ofPlan { (default : Plan) with
  len := "n", arg := some "p", locals := [("j",.lit 0)], paths := [path],
  guard := .op "<" (.var "j") (.var "n") }
private def cap := (s.axis 2).minus (s.axis 0)
private def e : Edge := ⟨0, [cap.offset 1], s.images path.values⟩
private def start := entry s [] ((s.axis 2).offset 1)
private def move := Failure.step s [] [cap] e cap
private def stop := Failure.finish s [] [] [cap.mul (-1)] cap

theorem init : ¬ Valid start :=
  refute (search_sound (v := [0,0,0]) (n := 1) (by rfl))

theorem next : ¬ Valid move :=
  refute (search_sound (v := [1,0,0]) (n := 2) (by rfl))

theorem exit : ¬ Valid stop :=
  refute (sound (v := [0,0,1]) (by rfl))

theorem budget :
    diagnose move 0 = .exhausted ∧ diagnose move 1 = .exhausted ∧
    diagnose move 2 = .found [1,0,0] ∧ check move [1,0,0] = true :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem malformed :
    diagnose {move with images := some [none]} 2 = .missingImage ∧
    diagnose {move with goal := ⟨[0,0,0,1],0⟩} 2 = .badWidth ∧
    check move [1,0] = false ∧ check move [0,0,0] = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem unknown :
    prune s [] [e] 1 1 [cap] = [cap] ∧
    prune s [] [{e with next := [none]}] 2 1 [cap] = [cap] ∧
    prune s [] [e] 2 1 [cap] = [] := ⟨rfl,rfl,rfl⟩

theorem intact (v : List Int) : check (Failure.finish s [] [cap] [cap.mul (-1)] cap) v = false := by
  apply valid_no_hit
  intro a b applies
  have same : b = a := applies.2.2.1
  rw [same]
  exact (applies.2.1 cap (by simp [Failure.finish])).2

#print axioms Failure.sound
#print axioms Failure.search_sound
#print axioms Failure.refute
#print axioms Failure.valid_no_hit
#print axioms init
#print axioms next
#print axioms exit
#print axioms budget
#print axioms malformed
#print axioms unknown
#print axioms intact
end Theseus.Tests.FailureControls

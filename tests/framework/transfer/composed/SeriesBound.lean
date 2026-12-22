import BindCalls
import RecurrenceSource

/-! The two contracts are parameters. No provider, previous caller
    proof or closed execution enters the binding. -/
namespace PublicCalls.SeriesBound
open Theseus Theseus.Framework Theseus.Tests.RecurrenceSource Theseus.RollbackTrace

def q := cpp_select% (PublicCalls.bind program_declarations "series" "series" 3)
def result (n : Int) : Result := ⟨n,3,fun _ => []⟩

theorem selections :
    select program_declarations (.free "series") (some "int (int) noexcept") = .ok q.first ∧
    select program_declarations (.free "series") (some "int (int) noexcept") = .ok q.second ∧
    q.first.signature = ⟨[(.int,false)],.int,true,false⟩ ∧
    q.second.signature = ⟨[(.int,false)],.int,true,false⟩ :=
  ⟨q.left.selected,q.right.selected,q.left.signature,q.right.signature⟩

theorem shape : Entry program q.site q.first.key q.second.key 3 := q.entry

theorem pending (left : Contract program q.first.key 3 (result 8))
    (right : Contract program q.second.key 8 (result 40)) :
    Complete program (thenResult (result 8) (result 40)) :=
  q.pending left right (by decide)

theorem observes {a b : Result} (left : Contract program q.first.key 3 a)
    (right : Contract program q.second.key a.value b) (room : 1 + (a.slots + b.slots) ≤ 2^31)
    {w : Logic.Word} {o : Outcome} (path : Walk program .all (initial program) w (.final o)) :
    w = a.events 1 ++ b.events (1+a.slots) ∧ o = .normal b.value :=
  (q.pending left right room).observes path

theorem wrongLiteral {s : Site} : ¬Entry program s q.first.key q.second.key 4 := by
  intro bad
  exact (by decide : (3 : Int) ≠ 4) (shape.matches bad).2.2

theorem swappedInner {s : Site} : ¬Entry program s q.main.key q.second.key 3 := by
  intro bad
  exact (by decide +kernel : q.first.key ≠ q.main.key) (shape.matches bad).1

theorem swappedOuter {s : Site} : ¬Entry program s q.first.key q.main.key 3 := by
  intro bad
  exact (by decide +kernel : q.second.key ≠ q.main.key) (shape.matches bad).2.1

theorem wrongArgument :
    accepted (PublicCalls.bind program_declarations "series" "series" 4) = false := rfl

theorem otherOperation :
    accepted (PublicCalls.bind program_declarations "reverse_checksum" "series" 3) = false := rfl

theorem wrongException :
    accepted (PublicCalls.bind program_declarations "series" "series" 3 false) = false := rfl

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  for n in env.header.moduleNames do
    if n.getRoot.toString.startsWith "Series" ||
        (n.getRoot.toString.startsWith "Recurrence" && n != `RecurrenceSource) then
      throwError "unexpected provider or earlier caller {n}"

#print axioms q
#print axioms selections
#print axioms shape
#print axioms pending
#print axioms observes
#print axioms wrongLiteral
#print axioms swappedInner
#print axioms swappedOuter
#print axioms wrongArgument
#print axioms otherOperation
#print axioms wrongException
end PublicCalls.SeriesBound

import InvariantList
import InvariantSeries

/-! Demonstrate failures on the actual selected inputs. Truncation
leaves obligations open. Only a checked legal state refutes an atom. -/
namespace Theseus.Tests.InvariantControls
open Framework Framework.Invariant Framework.Recurrence RecurrenceCases InvariantCases

def first := seed scalarTask
def second := scalarTask.next first
def last := scalarTask.next second

theorem badInitiation :
    (Event.enter first).Legal scalarTask ∧
      Atom.test scalarTask first (.positive .x) = false :=
  witness (atom := .positive .x) scalarReplay.trace rfl

theorem badPreservation :
    Atom.test scalarTask second (.linear .y 1) = true ∧
    (Event.move second last).Legal scalarTask ∧
    Atom.test scalarTask last (.linear .y 1) = false :=
  ⟨rfl,witness (atom := .linear .y 1) scalarReplay.trace rfl⟩

theorem badFinal :
    (Event.leave last).Legal scalarTask ∧ Atom.test scalarTask last .tight = false ∧
      last.limit = 3 ∧ last.point.x = 4 ∧ last.point.y = 8 := by
  have actual := witness (e := .leave last) (atom := .tight) scalarReplay.trace rfl
  exact ⟨actual.1,actual.2,rfl,rfl,rfl⟩

/-- A real physical call on the odd interval. The second increment
crosses 3 and the return is 8 for either guard evaluation order. -/
theorem physical (i : Info) :
    ∃ out, Logic.Indexed.Changes {} out 3 (fun _ => False) ∧
      Logic.To RecurrenceSource.program (.live [.invoke i seriesDecl.key [0]] [.num 3] {})
        (.live [] [.num 8] out) :=
  InvariantSeries.call (n := 3) rfl (by decide) (by decide) (by decide)
    (fun _ _ => rfl) rfl

def root := seed listTask
def moved := listTask.next root
def reversed := listTask.next (listTask.next moved)

theorem badOrder :
    (Event.move root moved).Legal listTask ∧
    Atom.test listTask moved .append = false :=
  witness (atom := .append) listReplay.trace rfl

theorem badFinalOrder :
    (Event.leave reversed).Legal listTask ∧
    Atom.test listTask reversed .forward = false :=
  witness (atom := .forward) listReplay.trace rfl

theorem stuck :
    ∃ a b, Event.move root moved = .move a b ∧ (Event.move root moved).Legal listTask ∧
      ¬ Rank.elapsed.eval b < Rank.elapsed.eval a :=
  blocked (rank := .elapsed) listReplay.trace rfl

/-- All tried but absent candidates have witnesses, including those
for which no one-off test is written above. -/
theorem replayRemoval (a : Atom) (tried : a ∈ pool listTask) (gone : a ∉ listProposal.atoms) :
    ∃ e ∈ probes listTask, e.Legal listTask ∧ a.test listTask e.point = false := by
  apply listReplay.rejected _ gone
  exact tried

def limited : Budget := ⟨12,4⟩
def partialResult := suggest scalarTask limited

#eval issues scalarTask limited partialResult

theorem pending :
    partialResult.rank = none ∧ partialResult.coefficient = none ∧
    check scalarTask partialResult scalarC = false ∧
    issues scalarTask limited partialResult ≠ [] := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro miss; contradiction

theorem fallback : accepted InvariantCases.pending = false := rfl

/-- Budget exhaustion alone cannot refute the omitted conservation law.
Its universal proof is still available under the original domain. -/
theorem unknown :
    Atom.curve scalarC ∉ partialResult.atoms ∧
    ∀ e ∈ probes scalarTask, e.bad scalarTask (.curve scalarC) = false := by
  refine ⟨by decide,?_⟩
  exact (survives (d := scalarTask) (xs := (pool scalarTask).take 128)
    (es := probes scalarTask) (a := .curve scalarC) |>.mp
    (show Atom.curve scalarC ∈ scalarProposal.atoms by decide)).2

def noRank : Script := {listProposal with rank := none}
def noShape : Script := {listProposal with atoms := listProposal.atoms.erase .reverse}
def spurious : Script := {scalarProposal with atoms := .upper .x :: scalarProposal.atoms}

theorem mandatoryChecks :
    check listTask noRank listC = false ∧ check listTask noShape listC = false ∧
    check scalarTask spurious scalarC = false := ⟨rfl,rfl,rfl⟩

/-- Omitting a redundant bound requires checking the new conjunction,
including all remaining obligations under its weaker hypothesis. -/
def weaker : Script := {listProposal with atoms := listProposal.atoms.erase (.nonneg .y)}

theorem weakProof : Laws listTask weaker listC := certified rfl

theorem recheck {α} [DecidableEq α] {a : View α}
    (ok : weaker.Holds listTask a) (model : Model listTask a) (yes : listTask.enabled a = true) :
    weaker.Holds listTask (listTask.next a) ∧
    weaker.measure (listTask.next a) < weaker.measure a :=
  weakProof.advance ok model yes

def stale := {series with pair := {series.pair with d := 1}}

theorem changedStride :
    ¬ Replay seriesSite scalarOrigin 8 stale scalarTask {} scalarProposal scalarC := by
  intro h
  have conflict := scalarReplay.bound.generated.symm.trans h.bound.generated
  have same := congrArg (fun x : Candidate => x.pair.d) (Except.ok.inj conflict)
  change (2 : Int) = 1 at same
  contradiction

theorem wrongPosition :
    ¬ Replay checksumSite scalarOrigin 9 checksum listTask {} listProposal listC := by
  intro h
  have bad := h.bound.found
  have miss := congrArg (fun n : Option Occurrence.Node => match n with
    | some (.stmt (.loop ..)) => true
    | _ => false) bad
  change false = true at miss
  contradiction

theorem badBudget :
    ¬ Replay checksumSite listOrigin 9 checksum listTask ⟨129,32⟩ listProposal listC := by
  intro h
  have bad := h.within
  contradiction

/-- The arithmetic certificate cannot establish the physical lookup,
ownership or generation of any local slot. -/
theorem aliasRejected {all : List Library.IntList.Node} {e : RecurrenceChecksum.Env all}
    {m : Memory} {a : RecurrenceChecksum.Index} (same : e.vars.counter = e.vars.total) :
    ¬ RecurrenceChecksum.At e a m := fun state => state.locals.different same

#print axioms unknown
#print axioms badPreservation
#print axioms recheck
#print axioms physical
end Theseus.Tests.InvariantControls

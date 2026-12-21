import RecurrenceCases
import Theseus.Framework.InvariantReplay

namespace Theseus.Tests.InvariantCases
open Logic Framework Framework.Recurrence Framework.Invariant RecurrenceCases

def scalarTask := cpp_select% (task series)
def listTask := cpp_select% (task checksum)

def scalarOrigin : Occurrence := ⟨``seriesDecl,[2]⟩
def listOrigin : Occurrence := ⟨``checksumDecl,[3]⟩

#eval IO.println (describe scalarTask {} scalarOrigin)
#eval IO.println (describe listTask {} listOrigin)

private theorem scalarSafe : SafeTrace scalarTask 4 (seed scalarTask) := by
  intro _
  refine ⟨⟨?_,?_,?_,?_,⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
  all_goals first | unfold Fits; decide | skip
  intro _
  refine ⟨⟨?_,?_,?_,?_,⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
  all_goals first | unfold Fits; decide | skip
  intro no
  contradiction

private theorem listSafe : SafeTrace listTask 4 (seed listTask) := by
  intro _
  refine ⟨⟨?_,?_,?_,?_,trivial,?_⟩,?_⟩
  all_goals first | unfold Fits; decide | skip
  intro _
  refine ⟨⟨?_,?_,?_,?_,trivial,?_⟩,?_⟩
  all_goals first | unfold Fits; decide | skip
  intro _
  refine ⟨⟨?_,?_,?_,?_,trivial,?_⟩,?_⟩
  all_goals first | unfold Fits; decide | skip
  intro no
  contradiction

def scalarRun := cpp_select% (Invariant.infer old (d := scalarTask) rfl scalarSafe)
def listRun := cpp_select% (Invariant.infer updated (d := listTask) rfl listSafe)
def scalarProposal := scalarRun.script
def listProposal := listRun.script
def scalarC := scalarRun.c
def listC := listRun.c

theorem scalarReplay : Replay seriesSite scalarOrigin 8 series scalarTask {} scalarProposal scalarC :=
  scalarRun.replay

theorem listReplay : Replay checksumSite listOrigin 9 checksum listTask {} listProposal listC :=
  listRun.replay

def pending := Invariant.infer old (d := scalarTask) rfl scalarSafe ⟨12,4⟩

#eval match pending with
  | .error diagnostics => diagnostics
  | .ok _ => ["unexpected success"]

theorem picks :
    scalarC = -4 ∧ scalarProposal.rank = some .distance ∧ scalarProposal.atoms.length = 5 ∧
    listC = 1 ∧ listProposal.rank = some .remaining ∧ listProposal.atoms.length = 7 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms scalarReplay
#print axioms listReplay
end Theseus.Tests.InvariantCases

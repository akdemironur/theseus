import tests.framework.lowering.EntryChecked
import tests.framework.lowering.ExitSites

namespace Theseus.Tests.Lowering.EntryCases
open Framework Framework.Lower Framework.Lower.Entry EntryChecked ExitSites

theorem installedSum (n : Int) : prepare {} (sumArg n) = .ok (sumStore n) := rfl

theorem installedFind (v : Value) :
    prepare (findCaller v) (findArg ⟨1,0⟩) = .ok (findStore v) := rfl

theorem referent (v : Value) :
    (findCaller v).element ⟨1,0⟩ = .ok keyBlock ∧
    keyBlock.ty = some (.record "SearchKey") ∧ keyBlock.phase = .live ∧
    (findStore v).blocks = (findCaller v).blocks ∧
    (findStore v).lookup find.arg.id = .ok (.loc ⟨1,0⟩) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Reconstruct the typed path from the reached exit segments. The
    complete imported result of Passage is not needed for this step. -/
private theorem fromPassage {f : Fn} {d : Definition program} {site : String}
    {caller start skip test ret done : Memory} {a : Actual f}
    {ord : Lower.Order} {front middle : Nat}
    (installed : prepare caller a = .ok start)
    (part : Passage f d caller (actual a) ord front middle start skip test ret done) :
    FromCall site a caller (front+13+middle+19+1+1) (.afterBind (.final (.normal 2))) := by
  apply FromCall.bound
  rw [Entry.first,installed]
  have p := extend (travel_path part.arrived) part.continuing.1
  have q := extend (extend p part.body.1) part.leaving.1
  have last : Prefix 1 (returned done) (.final (.normal 2)) := .cons (.take ord) .refl
  exact extend (k := 1) q last

/-- Checked scope and block contents both before binding and after
    leaving the parameter scope. -/
theorem fieldSurvives :
    (findCaller (.num 2)).member (.loc ⟨1,0⟩) field.id = .ok (.loc ⟨2,0⟩) ∧
    (findCaller (.num 2)).load (.loc ⟨2,0⟩) = .ok (.num 2) ∧
    findDone.scopes = (findCaller (.num 2)).scopes ∧
    findDone.blocks[1]? = some (some keyBlock) ∧
    findDone.blocks[2]? = some (some (numBlock (.num 2))) ∧
    findDone.load (.loc ⟨2,0⟩) = .ok (.num 2) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sumRun (site : String) :
    Steps program .all 160 (.live [.invoke (intR site) sum.key [0]] [.num 2] {})
      (.final (.normal 2)) ∧
    Ledger.Walk program .all (.live [.invoke (intR site) sum.key [0]] [.num 2] {}) []
      (.final (.normal 2)) := by
  have path : FromCall site (sumArg 2) {} 160 (.afterBind (.final (.normal 2))) :=
    fromPassage (installedSum 2) sumPassage
  exact sumFromCall rfl (by simp [Flat]) path

theorem findRun (site : String) :
    Steps program .all 144 (.live [.invoke (intR site) find.key [0]] [.loc ⟨1,0⟩]
      (findCaller (.num 2))) (.final (.normal 2)) ∧
    Ledger.Walk program .all (.live [.invoke (intR site) find.key [0]] [.loc ⟨1,0⟩]
      (findCaller (.num 2))) [] (.final (.normal 2)) := by
  have path : FromCall site (findArg ⟨1,0⟩) (findCaller (.num 2)) 144
      (.afterBind (.final (.normal 2))) := fromPassage (installedFind _) findPassage
  exact findFromCall rfl (by simp [Flat,findCaller]) path

theorem lateFault (site : String) :
    Steps program .all 38 (.live [.invoke (intR site) find.key [0]] [.loc ⟨1,0⟩]
      (findCaller .uninit)) (.final (.fault missing)) ∧
    Ledger.Walk program .all (.live [.invoke (intR site) find.key [0]] [.loc ⟨1,0⟩]
      (findCaller .uninit)) [] (.final (.fault missing)) := by
  have path : FromCall site (findArg ⟨1,0⟩) (findCaller .uninit) 38
      (.afterBind (.final (.fault missing))) := .bound typedFault
  exact findFromCall rfl (by simp [Flat,findCaller]) path

#print axioms installedSum
#print axioms installedFind
#print axioms referent
#print axioms fieldSurvives
#print axioms sumRun
#print axioms findRun
#print axioms lateFault
end Theseus.Tests.Lowering.EntryCases

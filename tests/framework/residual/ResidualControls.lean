import ResidualOperations

namespace ResidualCases
open Theseus Theseus.Framework.Residual Theseus.Logic InvokeCases Theseus.Library.Queue

def isTest : Row → Bool
  | .test .. => true
  | _ => false

/-- Exact positions of all branch points in the two selectors. -/
theorem guards :
    eraseRows.map isTest = [true,false] ∧
    queueRows.map isTest = [true,false,false,false,true,false,false,false] := ⟨rfl,rfl⟩

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

def Guarded (p : Program) (qs : List Site) (rs : List Row) (i : Nat) : Prop :=
  ∃ q s t yes no, qs[i]? = some q ∧ statement p q = some s ∧
    rs[i]? = some (.test t yes no) ∧
    ∀ (m out : Memory) (k : Code) (vs : Stack) (v : Value) (b : Bool)
      (P : Assertion) hist post, Eval p t m v out → truth v = .ok b →
      (P ⊢ wp p (.live ((if b then yes else no) ++ k) vs out) hist post) →
      P ⊢ wp p (.live (.exec s :: k) vs m) hist post

theorem guarded {p qs rs} {i : Nat} (ok : specialize p qs = some rs)
    (which : (rs.map isTest)[i]? = some true) : Guarded p qs rs i := by
  obtain ⟨_,len,_⟩ := complete ok
  have lt := (List.getElem?_eq_some_iff.mp which).choose
  rw [List.length_map,← len] at lt
  have atQ := List.getElem?_eq_getElem lt
  obtain ⟨s,r,hs,hr,_⟩ := atSite ok atQ
  rw [List.getElem?_map,hr] at which
  cases r with
  | test t yes no =>
    exact ⟨qs[i],s,t,yes,no,atQ,hs,hr,fun _ _ _ _ _ _ _ _ _ => applyGuard ok atQ hs hr⟩
  | enter | emit => simp [isTest] at which

/-- Both Boolean outcomes of the loop, push and pop use the current
    source transition and admit arbitrary caller continuations. -/
theorem alternatives :
    Guarded erase eraseSites eraseRows 0 ∧
    Guarded library queueSites queueRows 0 ∧ Guarded library queueSites queueRows 4 :=
  ⟨guarded eraseBuilt rfl,guarded queueBuilt rfl,guarded queueBuilt rfl⟩
end

def dropYes : Row → Row
  | .test t _ no => .test t [] no
  | r => r

def firstBranch : Option (List State) → Bool
  | some [.live (.eval _ :: .choose _ yes _ :: _) _ _] => !yes.isEmpty
  | _ => false

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- All other key, position and path data are unchanged. -/
theorem wrongSkeleton :
    specialize erase [⟨"_Z9clear_allPii",0,[0],.branch⟩] = none ∧
    specialize library [⟨"_ZN8IntQueue8try_pushEi",1,[0,0],.loop⟩] = none ∧
    specialize library (queueSites ++ queueSites) = none := ⟨rfl,rfl,rfl⟩

/-- Dropping a branch preserves table length. It changes the observable
    outgoing control stack for every caller, including an empty caller. -/
theorem missingBranch (k : Code) (vs : Stack) (m : Memory) :
    interpret erase eraseSites 0 k vs m ≠ resumeAt (eraseRows.map dropYes) 0 k vs m ∧
    interpret library queueSites 0 k vs m ≠ resumeAt (queueRows.map dropYes) 0 k vs m ∧
    interpret library queueSites 4 k vs m ≠ resumeAt (queueRows.map dropYes) 4 k vs m := by
  rw [sound eraseBuilt,sound queueBuilt,sound queueBuilt]
  refine ⟨fun eq => ?_, fun eq => ?_, fun eq => ?_⟩ <;>
    exact Bool.noConfusion (show true = false from congrArg firstBranch eq)

theorem refused :
    specialize erase eraseSites ≠ some (eraseRows.map dropYes) ∧
    specialize library queueSites ≠ some (queueRows.map dropYes) := by
  have bad := missingBranch [] [] {}
  exact ⟨fun eq => bad.1 (sound eq 0 _ _ _), fun eq => bad.2.1 (sound eq 0 _ _ _)⟩

end ResidualCases

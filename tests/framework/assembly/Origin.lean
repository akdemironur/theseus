import Theseus.Framework.Binding
import A
import B
import AB
import BA
import ClientAB
import ClientBA

/-! The generated declaration tables describe the headers. The client
translation adds one definition, main, outside the header table. -/
namespace AssemblyOrigin
open Theseus Framework Pair
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev Label := String × String × String × String
abbrev Entry := String × Label

def callable (r : Label) : Bool :=
  ["FunctionDecl","CXXConstructorDecl","CXXMethodDecl","CXXDestructorDecl"].contains r.1

def key (e : Entry) := e.2.2.2.1

variable {p q : Program}

def paths (d : Declarations p) := d.files.map Prod.fst

/-- One entry per declaration, retaining its actual source file. -/
def entries (d : Declarations p) : List Entry :=
  d.files.flatMap fun g => g.2.map (Prod.mk g.1)

def calls (d : Declarations p) := (entries d).filter (fun e => callable e.2)
def keys (d : Declarations p) := (calls d).map key

structure Apart (d : Declarations p) (e : Declarations q) : Prop where
  origins : ∀ path ∈ paths d, path ∉ paths e
  declarations : ∀ k ∈ keys d, k ∉ keys e

/-- The ordered definition list matches every callable row after removing
the named absences. A separately accounted suffix may come from the client.
Record and field rows have no callable ABI key. -/
structure Covered (d : Declarations p) (missing extra : List String) : Prop where
  groups : ∀ g ∈ d.files, g.1 ≠ "" ∧ g.2 ≠ []
  labels : ∀ e ∈ entries d, e.2.2.1 ≠ "" ∧ (callable e.2 = true ↔ key e ≠ "")
  typed : ∀ e ∈ calls d, e.2.2.2.2 ≠ ""
  unique : (keys d).Nodup
  fresh : ∀ k ∈ extra, k ∉ keys d
  ordered : p.funcs.map Func.name = (keys d).filter (fun k => !missing.contains k) ++ extra
  outside : (p.funcs.map Func.name).filter (fun k => !(keys d).contains k) = extra
  defined : (p.funcs.map Func.name).Nodup

variable {d : Declarations p} {missing extra : List String}

theorem Covered.association (h : Covered d missing extra) {f : Func} (mem : f ∈ p.funcs)
    (header : f.name ∉ extra) :
    ∃ g ∈ d.files, ∃ r ∈ g.2, g.1 ≠ "" ∧ callable r = true ∧
      r.2.1 ≠ "" ∧ r.2.2.1 = f.name ∧ f.name ≠ "" ∧ r.2.2.2 ≠ "" ∧ f.name ∉ missing := by
  have bound : f.name ∈ p.funcs.map Func.name := List.mem_map.mpr ⟨f,mem,rfl⟩
  rw [h.ordered] at bound
  obtain ⟨present,kept⟩ := List.mem_filter.mp ((List.mem_append.mp bound).resolve_right header)
  obtain ⟨e,occ,eq⟩ := List.mem_map.mp present
  obtain ⟨row,kind⟩ := List.mem_filter.mp occ
  obtain ⟨name,abi⟩ := h.labels e row
  have ty := h.typed e occ
  obtain ⟨g,atGroup,atRow⟩ := List.mem_flatMap.mp row
  obtain ⟨r,atDecl,rfl⟩ := List.mem_map.mp atRow
  exact ⟨g,atGroup,r,atDecl,(h.groups g atGroup).1,kind,name,eq,
    eq ▸ abi.mp kind,ty,by simpa using kept⟩

theorem Covered.realized (h : Covered d missing extra) {k : String}
    (listed : k ∈ keys d) (live : k ∉ missing) : ∃ f ∈ p.funcs, f.name = k := by
  apply List.mem_map.mp
  rw [h.ordered]
  exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨listed,by simp [live]⟩))

def owner := "examples/deterministic/b/owner.hpp"
def copyKey := "_ZN9OwnerCellC1ERKS_"
def assignKey := "_ZN9OwnerCellaSERKS_"
def deleted := [copyKey,assignKey]

/-- The two exact source declarations survive, including the signatures.
Each actual machine lookup has no matches and no constant-function bit. -/
structure Missing (d : Declarations p) : Prop where
  rows : (calls d).filter (fun e => deleted.contains (key e)) =
    [(owner,"CXXConstructorDecl","OwnerCell",copyKey,"void (const OwnerCell &)"),
     (owner,"CXXMethodDecl","operator=",assignKey,"OwnerCell &(const OwnerCell &)")]
  copy : Binding.read p copyKey = ⟨copyKey,[],false⟩
  assign : Binding.read p assignKey = ⟨assignKey,[],false⟩

theorem Missing.absent (h : Missing d) {k : String} (mem : k ∈ deleted) :
    Binding.read p k = ⟨k,[],false⟩ ∧
    p.funcs.find? (·.name == k) = none ∧
    p.funcs.any (fun f => f.name == k && f.nonThrowing) = false := by
  have read : Binding.read p k = ⟨k,[],false⟩ := by
    simp only [deleted,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact h.copy
    · exact h.assign
  exact ⟨read,(Binding.fresh p k).absent (by rw [read])⟩

theorem filesAB : ab_declarations.files = a_declarations.files ++ b_declarations.files := rfl
theorem filesBA : ba_declarations.files = b_declarations.files ++ a_declarations.files := rfl
theorem clientAB : clientAB_declarations.files = ab_declarations.files := rfl
theorem clientBA : clientBA_declarations.files = ba_declarations.files := rfl
theorem apart : Apart a_declarations b_declarations := ⟨by decide,by decide⟩

theorem coveredA : Covered a_declarations [] [] :=
  ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,by decide⟩
theorem coveredB : Covered b_declarations deleted [] :=
  ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,by decide⟩
theorem coveredAB : Covered ab_declarations deleted [] :=
  ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,by decide⟩
theorem coveredBA : Covered ba_declarations deleted [] :=
  ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,by decide⟩
theorem coveredClientAB : Covered clientAB_declarations deleted ["main"] :=
  ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,by decide⟩
theorem coveredClientBA : Covered clientBA_declarations deleted ["main"] :=
  ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,by decide⟩

theorem missingB : Missing b_declarations := ⟨rfl,rfl,rfl⟩
theorem missingAB : Missing ab_declarations := ⟨rfl,rfl,rfl⟩
theorem missingBA : Missing ba_declarations := ⟨rfl,rfl,rfl⟩
theorem missingClientAB : Missing clientAB_declarations := ⟨rfl,rfl,rfl⟩
theorem missingClientBA : Missing clientBA_declarations := ⟨rfl,rfl,rfl⟩

structure Evidence : Prop where
  filesAB : ab_declarations.files = a_declarations.files ++ b_declarations.files
  filesBA : ba_declarations.files = b_declarations.files ++ a_declarations.files
  clientAB : clientAB_declarations.files = ab_declarations.files
  clientBA : clientBA_declarations.files = ba_declarations.files
  apart : Apart a_declarations b_declarations
  coveredA : Covered a_declarations [] []
  coveredB : Covered b_declarations deleted []
  coveredAB : Covered ab_declarations deleted []
  coveredBA : Covered ba_declarations deleted []
  coveredClientAB : Covered clientAB_declarations deleted ["main"]
  coveredClientBA : Covered clientBA_declarations deleted ["main"]
  missingB : Missing b_declarations
  missingAB : Missing ab_declarations
  missingBA : Missing ba_declarations
  missingClientAB : Missing clientAB_declarations
  missingClientBA : Missing clientBA_declarations

theorem origins : Evidence :=
  ⟨filesAB,filesBA,clientAB,clientBA,apart,coveredA,coveredB,coveredAB,coveredBA,
    coveredClientAB,coveredClientBA,missingB,missingAB,missingBA,missingClientAB,missingClientBA⟩

end AssemblyOrigin

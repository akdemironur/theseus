import A
import B
import AB
import BA
import Alternative
import ClientStepA
import ClientRefuseA
import ClientTransferB
import ClientRecoverB
import ClientAB
import ClientBA
import ClientStepAlternative
import ClientRefuseAlternative
import Theseus.Framework.Occurrence

/-! Bind the actual native imports. All positions are zero based.
    These are facts about the imported programs and source labels. -/
namespace Pair.Bindings
open Theseus Theseus.Framework

/-- Each executable adds exactly one main. All imported header bodies,
    layouts, constant-function metadata and declaration tables survive. -/
structure Aggregate {h p : Program} (header : Declarations h) (client : Declarations p)
    (index : Nat) : Prop where
  link : Header.Linked h p
  count : h.funcs.length = index
  extra : (p.funcs.drop index).map Func.name = ["main"]
  layouts : p.records = h.records
  constants : p.constantFns = h.constantFns
  labels : header.files = client.files

theorem stepA : Aggregate a_declarations clientStepA_declarations 14 :=
  ⟨by constructor <;> first | rfl | decide,rfl,rfl,rfl,rfl,rfl⟩
theorem refuseA : Aggregate a_declarations clientRefuseA_declarations 14 :=
  ⟨by constructor <;> first | rfl | decide,rfl,rfl,rfl,rfl,rfl⟩
theorem transferB : Aggregate b_declarations clientTransferB_declarations 5 :=
  ⟨by constructor <;> first | rfl | decide,rfl,rfl,rfl,rfl,rfl⟩
theorem recoverB : Aggregate b_declarations clientRecoverB_declarations 5 :=
  ⟨by constructor <;> first | rfl | decide,rfl,rfl,rfl,rfl,rfl⟩
theorem combinedAB : Aggregate ab_declarations clientAB_declarations 19 :=
  ⟨by constructor <;> first | rfl | decide,rfl,rfl,rfl,rfl,rfl⟩
theorem combinedBA : Aggregate ba_declarations clientBA_declarations 19 :=
  ⟨by constructor <;> first | rfl | decide,rfl,rfl,rfl,rfl,rfl⟩
theorem stepAlternative : Aggregate alternative_declarations clientStepAlternative_declarations 14 :=
  ⟨by constructor <;> first | rfl | decide,rfl,rfl,rfl,rfl,rfl⟩
theorem refuseAlternative : Aggregate alternative_declarations clientRefuseAlternative_declarations 14 :=
  ⟨by constructor <;> first | rfl | decide,rfl,rfl,rfl,rfl,rfl⟩

def nodeAt (p : Program) (i : Nat) (path : List Nat) : Option Occurrence.Node := do
  let f ← p.funcs[i]?
  (Occurrence.Node.stmt f.body).atPath path

def memberAt (p : Program) (i : Nat) (path : List Nat) : Option (String × String) := do
  let .expr (.member info _ field) ← nodeAt p i path | none
  return (field,info.atLoc)

def callAt (p : Program) (i : Nat) (path : List Nat) : Option String := do
  let .expr (.call _ key _) ← nodeAt p i path | none
  return key

def paramAt (p : Program) (i : Nat) : Option String := do
  let f ← p.funcs[i]?
  let x ← f.params[1]?
  return x.id

def aKey := "_ZN11Accumulator7advanceEv"
def aGet := "_ZNK11Accumulator3getEv"
def bKey := "_ZN9OwnerCellD1Ev"
def bMove := "_ZN9OwnerCell11transfer_toERS_"
def bGet := "_ZNK9OwnerCell3getEv"
def bReset := "_ZN9OwnerCell5resetEPi"

structure MethodAt {p : Program} (labels : Declarations p) (target : Target)
    (owner fieldName key signature : String) (rix fix : Nat)
    (ctorArg fieldId : String) (path : List Nat) (loc : String) : Prop where
  acceptedKey : accepted (select labels target (some signature) (some key)) = true
  methodName : (p.funcs[fix]?).map Func.name = some key
  lookup : p.funcs[fix]? = p.funcs.find? (·.name == key)
  layout : (p.records[rix]?).map Record.name = some owner
  source : accepted (field labels owner fieldName) = true
  first : ((p.records[rix]?).bind (fun r => r.fields[0]?)).map Param.id = some fieldId
  binds : memberAt p fix path = some (fieldId,loc)
  argument : paramAt p (fix-1) = some ctorArg

abbrev Advance {p} (d : Declarations p) (r f : Nat) (arg id : String) :=
  MethodAt d (.method "Accumulator" "advance") "Accumulator" "value" aKey
    "bool () noexcept" r f arg id [0,0,0,0,0] "examples/deterministic/a/accumulator.hpp:11:9"

abbrev Delete {p} (d : Declarations p) (r f : Nat) (arg id : String) :=
  MethodAt d (.destructor "OwnerCell") "OwnerCell" "ptr" bKey
    "void () noexcept" r f arg id [0,0,0,0,0] "examples/deterministic/b/owner.hpp:11:34"

theorem advanceA : Advance a_declarations 0 1 "d0" "d1" := by constructor <;> rfl
theorem advanceAB : Advance ab_declarations 0 1 "d0" "d1" := by constructor <;> rfl
theorem advanceBA : Advance ba_declarations 1 6 "d5" "d6" := by constructor <;> rfl
theorem deleteB : Delete b_declarations 0 1 "d0" "d1" := by constructor <;> rfl
theorem deleteAB : Delete ab_declarations 3 15 "d32" "d33" := by constructor <;> rfl
theorem deleteBA : Delete ba_declarations 0 1 "d0" "d1" := by constructor <;> rfl

theorem alternateFields :
    MethodAt alternative_declarations (.method "Accumulator" "advance") "Accumulator" "base" aKey
      "bool () noexcept" 0 1 "d0" "d1" [0,0,0,0,0,0]
      "examples/deterministic/alternative/accumulator.hpp:12:9" ∧
    accepted (field alternative_declarations "Accumulator" "accepted") = true ∧
    ((alternative.records[0]?).bind (fun r => r.fields[1]?)).map Param.id = some "d2" ∧
    memberAt alternative 1 [0,0,0,0,1,0] =
      some ("d2","examples/deterministic/alternative/accumulator.hpp:12:16") :=
  ⟨by constructor <;> rfl,rfl,rfl,rfl⟩

def absent {p : Program} (d : Declarations p) (key : String) :=
  d.files.any (fun f => f.2.any (fun row => row.2.2.1 == key)) = true ∧
    p.funcs.find? (·.name == key) = none

abbrev Deleted {p} (d : Declarations p) :=
  absent d "_ZN9OwnerCellC1ERKS_" ∧ absent d "_ZN9OwnerCellaSERKS_"

theorem deleted : Deleted b_declarations ∧ Deleted ab_declarations ∧ Deleted ba_declarations := by
  repeat' first | apply And.intro | rfl

abbrev Combined (p : Program) :=
  callAt p 19 [1,0,0] = some aKey ∧
  callAt p 19 [2,2,0,0] = some bMove ∧
  callAt p 19 [3,0] = some aGet

theorem sameClient :
    Combined clientAB ∧ Combined clientBA ∧ clientAB.funcs[19]? = clientBA.funcs[19]? ∧
    b.funcs.find? (·.name == aGet) = none :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl⟩

theorem otherClients :
    callAt clientStepA 14 [1,0,0] = some aKey ∧ callAt clientStepA 14 [2,0] = some aGet ∧
    callAt clientRefuseA 14 [2,0] = some aKey ∧ callAt clientRefuseA 14 [3,0] = some aGet ∧
    callAt clientStepAlternative 14 [1,0,0] = some aKey ∧
    callAt clientRefuseAlternative 14 [2,0] = some aKey ∧
    callAt clientTransferB 5 [2,0,0] = some bMove ∧ callAt clientTransferB 5 [4,0,0,0] = some bGet ∧
    callAt clientRecoverB 5 [2,0] = some bMove ∧ callAt clientRecoverB 5 [3,0] = some bReset ∧
    callAt clientRecoverB 5 [4,0,0] = some bMove ∧ callAt clientRecoverB 5 [5,0] = some bReset := by
  repeat' first | apply And.intro | rfl

/-- Equal main bodies do not license exchanging the aggregate headers. -/
theorem rejectSwapped :
    ¬Header.Linked ab clientBA ∧ ¬Header.Linked ba clientAB := by
  constructor
  · intro h
    have eq : some "Accumulator" = some "OwnerCell" :=
      congrArg (fun rs => rs.head?.map Record.name) h.records
    contradiction
  · intro h
    have eq : some "OwnerCell" = some "Accumulator" :=
      congrArg (fun rs => rs.head?.map Record.name) h.records
    contradiction

#print axioms stepA
#print axioms refuseA
#print axioms transferB
#print axioms recoverB
#print axioms combinedAB
#print axioms combinedBA
#print axioms stepAlternative
#print axioms refuseAlternative
#print axioms advanceA
#print axioms advanceAB
#print axioms advanceBA
#print axioms deleteB
#print axioms deleteAB
#print axioms deleteBA
#print axioms alternateFields
#print axioms deleted
#print axioms sameClient
#print axioms otherClients
#print axioms rejectSwapped
end Pair.Bindings

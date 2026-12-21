import OwnerDestroy
import Theseus.Logic.CheckedBatch
import Theseus.Logic.ArrayOwnership
import AB
import BA

/-! Import fresh declaration-bearing Programs from b/owner.hpp,
    ab/both.hpp and ba/both.hpp under Pair.b, Pair.ab and Pair.ba.
    Bind to the actual definitions before comparing machine behavior. -/
namespace BindingTest
open Theseus Theseus.Framework Theseus.Framework.Binding OwnerDestroy

def dtorAB := cpp_select%
  (select Pair.ab_declarations (.destructor "OwnerCell") (some "void () noexcept"))
def ptrAB := cpp_select% (field Pair.ab_declarations "OwnerCell" "ptr")

def dropAB : Destructor :=
  ⟨"OwnerCell",ptrAB.layout.record,read Pair.ab dtorAB.key,dtorAB.fn,rfl,rfl,rfl,rfl⟩

theorem validBA : dropB.In Pair.ba 0 1 := ⟨rfl,rfl,rfl,⟨rfl,rfl⟩⟩
theorem validAB : dropAB.In Pair.ab 3 15 := ⟨rfl,rfl,rfl,fresh _ _⟩

def memberPath := [0,0,0,0,0]
def site (f : Func) := (Occurrence.Node.stmt f.body).atPath memberPath
def nodeB := (site dropB.fn).get (by rfl)
def nodeAB := (site dropAB.fn).get (by rfl)
def memberB : Occurrence.At Pair.b ⟨``Pair.b,memberPath⟩ dropB.call.key dropB.signature 1 nodeB :=
  validB.atBody rfl
def memberBA : Occurrence.At Pair.ba ⟨``Pair.ba,memberPath⟩ dropB.call.key dropB.signature 1 nodeB :=
  validBA.atBody rfl
def memberAB : Occurrence.At Pair.ab ⟨``Pair.ab,memberPath⟩ dropAB.call.key dropAB.signature 15 nodeAB :=
  validAB.atBody rfl

def fieldRead (f : Func) : Option String :=
  match site f with
  | some (.expr (.member _ _ id)) => some id
  | _ => none

theorem exactSlots :
    ptrB.slot = 0 ∧ ptrAB.slot = 0 ∧
    fieldRead memberB.decl.fn = some ptrB.field.id ∧
    fieldRead memberBA.decl.fn = some ptrB.field.id ∧
    fieldRead memberAB.decl.fn = some ptrAB.field.id := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem sameSignature : dropB.call.key = dropAB.call.key ∧
    dropB.signature = dropAB.signature := ⟨rfl,rfl⟩

theorem shifted : fieldRead dropB.fn ≠ fieldRead dropAB.fn := by decide

theorem rejectLiteral : ¬ Holds Pair.ab dropB.call := by
  intro h
  have e : some dropB.fn = some dropAB.fn := h.first.symm.trans validAB.binding.first
  exact shifted (congrArg fieldRead (Option.some.inj e))

/-- This transport theorem covers only the call transition. -/
theorem preserved (obj : Value) (k : Code) (vs : Stack) (m : Memory) :
    destroyObject Pair.b dropB.call.key obj k vs m =
    destroyObject Pair.ba dropB.call.key obj k vs m :=
  validB.resume validBA obj k vs m

theorem preservedStep (mode : Policy) (obj : Value) (k : Code)
    (vs : Stack) (m : Memory) (u : State) :
    Step Pair.b mode (.live (.destroy dropB.call.key obj :: k) vs m) u ↔
    Step Pair.ba mode (.live (.destroy dropB.call.key obj :: k) vs m) u :=
  validB.binding.destroyStep validBA.binding mode obj k vs m u

def deleted := read Pair.b "_ZN9OwnerCellC1ERKS_"

theorem deletedAbsent :
    Pair.b_declarations.files.any (fun file =>
      file.2.any (fun d => d.1 == "CXXConstructorDecl" && d.2.2.1 == deleted.key)) = true ∧
    accepted (select Pair.b_declarations (.constructor "OwnerCell")
      (some "void (const OwnerCell &)")) = false ∧
    Pair.b.funcs.find? (·.name == deleted.key) = none ∧
    Pair.b.funcs.any (fun fn => fn.name == deleted.key && fn.nonThrowing) = false :=
  ⟨rfl,rfl,(fresh Pair.b deleted.key).absent rfl⟩

def missing := { Pair.b with funcs := Pair.b.funcs.filter (·.name != dropB.call.key) }

theorem rejectRemoval : ¬ Holds missing dropB.call := by
  intro h
  have e : none = some dropB.fn := h.first
  contradiction

theorem rejectCapture : ¬ Holds Pair.b (read missing dropB.call.key) := by
  intro h
  have e : some dropB.fn = none := validB.binding.first.symm.trans h.first
  contradiction

/-- Deliberate malformed Program pair. Appending a second candidate
    preserves the first lookup but changes the cleanup continuation. -/
def unguarded := { dropB.fn with nonThrowing := false }
def firstOnly := { Pair.b with funcs := [unguarded] }
def competing := { firstOnly with funcs := firstOnly.funcs ++ [dropB.fn] }

theorem competition :
    firstOnly.funcs.find? (·.name == dropB.call.key) =
      competing.funcs.find? (·.name == dropB.call.key) ∧
    firstOnly.funcs.any (fun f => f.name == dropB.call.key && f.nonThrowing) = false ∧
    competing.funcs.any (fun f => f.name == dropB.call.key && f.nonThrowing) = true ∧
    accepted (definition competing dropB.call.key) = false := ⟨rfl,rfl,rfl,rfl⟩

theorem rejectCompetition : ¬ Holds competing (read firstOnly dropB.call.key) := by
  intro h
  have e : true = false := h.barrier
  contradiction

/- These are local states at the destruction instruction. The arbitrary
   storage and frame theorem is in OwnerDestroy. Program reachability is
   a separate claim. -/
open Theseus.Logic Theseus.Library

def exampleSite : Unique.Site := ⟨"owner",2,3⟩

def allocation : Block :=
  { storage := .dynamic false, ty := some .int, size := 1, fill := .uninit,
    cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num 23) }

def start (q : Unique.Point) : Memory :=
  { blocks := #[none,some allocation,some ((OwnerDestroy.cell exampleSite).header .live),
      some (exampleSite.image q)] }

theorem ready (q : Unique.Point) (ok : q = none ∨ q = some 1) :
    Ready (start q) exampleSite q := by
  refine ⟨by decide,by decide,rfl,⟨by decide,rfl,Nat.zero_lt_succ 0,rfl,rfl,rfl,rfl,
    Unique.ptr_shape q,rfl⟩,?_⟩
  rcases ok with rfl|rfl
  · trivial
  · exact ⟨allocation,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

/-- The nonempty owner discharges its allocation. Empty cleanup preserves
    the live, unrelated allocation. Neither case permits a second entry. -/
theorem witnessed (q : Unique.Point) (ok : q = none ∨ q = some 1) (k : Code) (vs : Stack) :
    ∃ out, Segment Pair.b (.live (.destroy dropB.call.key (.loc exampleSite.loc) :: k) vs (start q))
        (.live k vs out) [.entered ⟨exampleSite.loc,0,dropB.call.key⟩] ∧
      out.blocks.size = 5 ∧
      (q = some 1 → out.blocks[1]? = some none) ∧
      (q = none → out.blocks[1]? = some (some allocation)) ∧
      ∀ r, ¬ Ready out exampleSite r := by
  obtain ⟨out,path,gone⟩ := destroy k vs (ready q ok) (by change 5 ≤ 2^31; decide)
  refine ⟨out,path,gone.size,fun owned => gone.expired 1 (.inr owned),?_,?_⟩
  · intro empty
    subst q
    exact gone.other 1 (by decide) (by simp [Unique.Site.ownsBlock,exampleSite])
  · intro r h
    have eq := (gone.expired exampleSite.root (.inl (.inl rfl))).symm.trans h.header
    cases Option.some.inj eq

def pending (p : Program) :=
  match autoDestroy p dropB.call.key (.loc exampleSite.loc) [] [] (start (some 1)) with
  | .live code _ _ => some code.length
  | _ => none

theorem changedDispatch :
    pending missing = none ∧ pending firstOnly = some 4 ∧
    pending competing = some 5 ∧ pending Pair.b = some 6 := ⟨rfl,rfl,rfl,rfl⟩

noncomputable section
open Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def full := resources exampleSite (some (1,23))

theorem issued (γ : GName) :
    heap γ {} ⊢ |==> (heap γ (start (some 1)) ∗ tickets γ full) :=
  issue_checked (by decide) rfl

/-- A mistaken null pointer assertion and a stale member generation
    both fail the independent physical permission check. -/
theorem invalidBindings :
    (checkBatch (start (some 1)) (resources exampleSite none)).isSome = false ∧
    (checkEntry (start (some 1)) (cellKey exampleSite.field)
      (.cell 1 (.ptr .int) .live (Unique.ptr (some 1)))).isSome = false := ⟨rfl,rfl⟩

def borrowed : Batch :=
  OwnerDestroy.record exampleSite (some 1) ++ [(cellKey ⟨1,0⟩,intEntry 0 23)]

/-- Even with the complete object and the value of the dynamic integer,
    a borrower lacks the allocation ticket needed by the destructor. -/
theorem cannotRetireWithoutAllocation {dead : Memory} (gone : dead.blocks[1]? = some none) :
    ¬ ∀ γ, iprop(heap γ (start (some 1)) ∗ tickets γ borrowed ⊢ |==> heap γ dead) := by
  apply borrow_cannot_free (m := {}) (kind := .dynamic false) (t := .int) (n := 1)
    (P := fun γ => tickets γ borrowed) _ gone
  intro γ
  exact issue_checked (xs := (ownerKey 1,.owner (.dynamic false) .int 1) :: borrowed)
    (m := start (some 1)) (by decide) rfl
end

#print axioms issued
#print axioms invalidBindings
#print axioms cannotRetireWithoutAllocation
#print axioms ready
#print axioms witnessed
#print axioms changedDispatch
#print axioms preservedStep
#print axioms sameSignature
#print axioms exactSlots
#print axioms preserved
#print axioms rejectLiteral
#print axioms deletedAbsent
#print axioms rejectRemoval
#print axioms rejectCapture
#print axioms competition
#print axioms rejectCompetition
end BindingTest

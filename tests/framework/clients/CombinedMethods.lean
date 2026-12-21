import CombinedBindings
import AccumulatorMethods
import OwnerInstall
import OwnerBindings
import LinkedShift
import Theseus.Framework.ShiftInverse

/-! Use each transported proof at arbitrary supported target memories.
Inverse relabeling does not require callers to know the old layout. -/
noncomputable section
namespace Combined.Install
open Theseus Theseus.Framework Theseus.Framework.Transport Theseus.Logic Theseus.Logic.Indexed
open Theseus.Library Iris Iris.BI
open ShiftTest (a b)
open TransportSource (viewA SupportsA)
local bi (IProp CppGF)

variable {s : Accumulator.Site} {u : Unique.Site} {q : Unique.Point} {m : Memory}

def viewB := Owner.Move.view Owner.Native.abIds.field

theorem inverseB (support : viewB.supports m u q) :
    OwnerDestroy.Supports (b.action.memory m) u q := by
  change Owner.Move.Support Owner.Native.abIds.field m u q at support
  obtain ⟨v,member⟩ := support.member
  refine ⟨support.nz,support.before,Action.present support.header,⟨v,Action.present member⟩,?_⟩
  cases q with
  | none => trivial
  | some j =>
    obtain ⟨block,allocation,plain⟩ := support.target
    have stored := Action.present (a := b.action) allocation.present
    rw [Action.outside (by rw [allocation.ty]; simp)] at stored
    exact ⟨block,{allocation with present := stored},plain⟩

theorem destroyAB : Owner.Destroy Pair.clientAB Native.ab.b.destroy viewB := by
  intro γ m u h k vs support room
  have path := LinkedShift.destroy (h := h) γ vs k (inverseB support)
    (by rw [Action.size]; exact room)
  rw [b.involution] at path
  exact path

theorem destroyBA : Owner.Destroy Pair.clientBA Native.ba.b.destroy Owner.Provider.concrete :=
  Owner.Provider.destroyIn ⟨rfl,rfl,rfl,⟨rfl,rfl⟩⟩

theorem active (f : String) : Owner.Client.Active (Owner.Move.view f) := by
  constructor
  · intro m s q sup
    exact ⟨_,Owner.Move.Support.header sup,rfl⟩
  · intro m s d q r i x y ne own
    change Owner.Move.Support f m s q at x
    change Owner.Move.Support f m d r at y
    rintro (other|rfl)
    · exact x.disjoint y ne own other
    · exact x.outside y.target own
  · intro m s q h
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt (Owner.Move.Support.before h))

theorem inverseA (support : SupportsA m s) :
    Accumulator.Supports (a.action.memory m) s := by
  obtain ⟨cells,present⟩ := support.member
  exact ⟨a.action.direct support.direct,support.before,cells,Action.present present⟩

theorem advanceBA : Accumulator.Advance Pair.clientBA Native.ba.a.advance viewA := by
  intro γ m s n i k vs support range ordinary room
  have path := Transported.advance LinkedShift.toBA γ i vs k (inverseA support) range ordinary
    (by rw [Action.size]; exact room)
  rw [a.involution] at path
  exact path

theorem prefixA : Header.Linked Pair.a Pair.clientAB := by
  constructor <;> first | rfl | decide

theorem specAB :
    Accumulator.Spec Pair.clientAB Native.ab.a.advance Native.ab.a.get Accumulator.concrete :=
  Accumulator.Client.Single.spec prefixA

def getBA := cpp_select% (Framework.select Pair.ba_declarations
  (.method "Accumulator" "get") (some "int () const noexcept"))
def readBA := (a.expr Accumulator.getExpr)

theorem observerPosition : Pair.ba.funcs[7]? = some getBA.fn ∧
    Pair.clientBA.funcs[7]? = some getBA.fn ∧
    (Occurrence.Node.stmt getBA.fn.body).atPath [0,0,0] = some (.expr readBA) :=
  ⟨rfl,rfl,rfl⟩

theorem observerBA : Accumulator.Get Pair.clientBA Native.ba.a.get viewA := by
  intro γ m s n i k vs sup range ordinary room
  change SupportsA m s at sup
  have old := inverseA sup
  have lookup := old.read (γ := γ) (n := n)
  rw [Action.heap_eq] at lookup
  apply Rule.inspect lookup
  intro ready
  have cell := ready.slot
  have atField : (Accumulator.inside m s).member (.loc s.loc) ShiftTest.aMapped.field.id =
      .ok (.loc s.field) :=
    sup.direct.inside.member (f := ⟨ShiftTest.aMapped.field.id,false,some s.field,0⟩) rfl rfl
  have read : Eval Pair.clientBA readBA (Accumulator.inside m s) (.num n)
      (Accumulator.inside m s) := by
    have actual := a.action.slot cell
    rw [a.involution] at actual
    exact eval_read (Eval.member (sup.direct.self trivial) atField) (Method.slot actual) (by simp)
  have path : To Pair.clientBA (.live (.invoke i getBA.key [0] :: k) (.ptr s.loc :: vs) m)
      (.live k (.num n :: vs) (Method.padded m 1)) :=
    Method.observe (arg := .none) (result := .int) sup.direct (.inl rfl) trivial rfl
      (getBA.link (by constructor <;> first | rfl | decide)).found read i [0] _ vs k rfl ordinary room
  refine Rule.lift (exit := .value (.num n)) (out := Method.padded m 1) path ?_
  dsimp only [Accumulator.result,viewA,Accumulator.concrete]
  iintro ⟨W,A⟩
  imodintro
  iframe A
  isplitl [W]
  · iapply heap.transport (out := Method.padded m 1) _ sup.direct.runtime $$ W
    intro j block hb
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb
  ipureintro
  have kept := Changes.holes m 1 (fun _ => False)
  have shifted : SupportsA (a.action.memory (Method.padded (a.action.memory m) 1)) s :=
    TransportSource.supportA
    (old.preserve (Changes.holes _ 1 (fun _ => False)) id)
  rw [Action.padded,a.involution] at shifted
  exact ⟨rfl,rfl,range,shifted,kept⟩

theorem specBA : Accumulator.Spec Pair.clientBA Native.ba.a.advance Native.ba.a.get viewA :=
  ⟨advanceBA,observerBA⟩

#print axioms inverseB
#print axioms destroyAB
#print axioms destroyBA
#print axioms active
#print axioms inverseA
#print axioms advanceBA
#print axioms specAB
#print axioms observerPosition
#print axioms observerBA
#print axioms specBA
end Combined.Install

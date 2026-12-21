import PairBindings
import TransportSource
import Theseus.Framework.GuardedMode

/-! Manual realization of the shifted counter. The only program premise
    of the method proof identifies the actual target definition. The
    shared view describes caller resources and the receiver layout.
    Check both branches and the spatial update again on the target. -/
noncomputable section
namespace DirectA
open Theseus Theseus.Framework Theseus.Library Theseus.Logic Theseus.Logic.Indexed
open Accumulator (Site Bound own resources increment after next next_bound response)
open TransportSource (SupportsA viewA)
open ShiftTest (a aShifted aMapped)
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m out : Memory} {s : Site} {n : Int} {γ : GName}

abbrev Lookup (p : Program) :=
  p.funcs.find? (·.name == aShifted.key) = some aShifted.fn

def selected (lookup : Lookup p) : Definition p := ⟨aShifted.key,aShifted.fn,lookup⟩

/-- Only the BA aggregate is a literal prefix of this executable.
    The first function already differs for the standalone library. -/
theorem rejectPrefix : ¬Header.Linked Pair.a Pair.clientBA := by
  intro link
  have bad := congrArg (fun fs => fs.head?.map Func.name) link.funcs
  exact (by decide : Pair.a.funcs.head?.map Func.name ≠
    (Pair.clientBA.funcs.take Pair.a.funcs.length).head?.map Func.name) bad

theorem lookupBA : Lookup Pair.clientBA :=
  (aShifted.link Pair.Bindings.combinedBA.link).found

/-- The key agrees, yet reusing the original body would select the
    old field at the guard. -/
def guardId (fn : Func) : Option String := do
  let .expr (.member _ _ id) ← (Occurrence.Node.stmt fn.body).atPath Accumulator.guardPath
    | none
  return id

theorem rejectBody : ShiftTest.aOriginal.key = aShifted.key ∧
    Pair.clientBA.funcs.find? (·.name == aShifted.key) ≠ some ShiftTest.aOriginal.fn := by
  refine ⟨rfl,?_⟩
  intro wrong
  have bad := congrArg guardId (Option.some.inj (wrong.symm.trans lookupBA))
  exact (by decide : some ShiftTest.aField.field.id ≠ some aMapped.field.id) bad

abbrev Cell (m : Memory) (s : Site) (n : Int) :=
  Slot m s.field (s.storage m) 0 .int .live (.num n)

theorem inspect : heap γ m ∗ own γ s n ⊢ ⌜Cell m s n⌝ := by
  simp only [own,resources,tickets]
  iintro ⟨W,-,-,X,-⟩
  have read : heap γ m ∗ ticket γ (cellKey s.field) (intEntry 0 n) ⊢
      ⌜∃ b, Slot m s.field b 0 .int .live (.num n)⌝ := Indexed.agreement
  ihave %slot := read $$ [$W $X]
  ipureintro
  obtain ⟨b,h⟩ := slot
  have atMember : m.blocks[s.member]? = some (some b) := h.present
  unfold Cell
  rwa [show s.storage m = b by simp [Site.storage,atMember]]

theorem locate (support : SupportsA m s) (cell : Cell m s n) :
    Located m aMapped.layout.owner s.loc .none aMapped.field.id
      s.field (s.storage m) 0 .int (.num n) :=
  ⟨ReceiverField.inside (member := ⟨aMapped.field.id,false,some s.field,0⟩)
    support.direct rfl rfl trivial,cell,by simp⟩

/-- The field tests, early return and assignment use the selected BA
    function. Operand orders are handled by the ordinary Eval rules. -/
theorem stepRun (lookup : Lookup p) (support : SupportsA m s)
    (cell : Cell m s n) (range : Bound n) :
    MethodRun (selected lookup) s.loc .none m (after m s n) (response n) := by
  have field := locate support cell
  by_cases full : n = 10
  · simp only [response,after,full,↓reduceIte]
    cpp_guard_invoke support.direct
    apply Guarded.early
    · exact methodBinary field.read (methodLiteral (x := 10) rfl) rfl rfl rfl rfl rfl (methodEq full)
    · exact Eval.lit
    · rfl
  · simp only [response,after,full,↓reduceIte]
    unfold increment
    have fits : Fits (n+1) := by unfold Bound at range; unfold Fits; omega
    cpp_guard_invoke support.direct
    apply Guarded.allow
    · exact methodBinary field.read (methodLiteral (x := 10) rfl) rfl rfl rfl rfl rfl (methodNe full)
    refine Guarded.last (field.assign ?_) Eval.lit
    exact Eval.add rfl (fun _ _ => rfl) field.read (methodLiteral (x := 1) rfl) fits

theorem effects (cell : Cell m s n) :
    Changes m (after m s n) 1 (fun j => n ≠ 10 ∧ j = s.member) := by
  unfold after
  split
  · exact Changes.holes m 1 _
  · rename_i live
    exact (Changes.write (W := fun j => n ≠ 10 ∧ j = s.member)
      cell (.num (n+1)) ⟨live,rfl⟩).trans (Changes.holes _ _ _)

theorem preserve (support : SupportsA m s)
    (frame : Changes m out 1 (fun j => n ≠ 10 ∧ j = s.member)) : SupportsA out s := by
  have lt : s.root < m.blocks.size :=
    (Array.getElem?_eq_some_iff.mp support.direct.present).choose
  have root := frame.same s.root lt (fun bad => Nat.ne_of_lt support.before bad.2)
  refine ⟨support.direct.transport root (frame.runtime support.direct.runtime),support.before,?_⟩
  obtain ⟨cells,stored⟩ := support.member
  obtain ⟨newCells,present⟩ := frame.shape _ _ stored
  exact ⟨newCells,present⟩

theorem pad (runtime : m.constantFloor = none) :
    heap γ m ⊢ heap γ (Method.padded m 1) :=
  heap.transport (fun _ _ hb =>
    (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb) runtime

theorem update (cell : Cell m s n) :
    heap γ m ∗ own γ s n ⊢ |==> (heap γ (after m s n) ∗ own γ s (next n)) := by
  unfold after next
  by_cases full : n = 10
  · simp only [full,↓reduceIte]
    iintro ⟨W,X⟩
    imodintro
    iframe X
    iapply pad cell.runtime $$ W
  · simp only [full,↓reduceIte,increment,own,resources,tickets,intEntry]
    iintro ⟨W,H,M,X,-⟩
    have write := Indexed.write (γ := γ) cell (w := .num (n+1)) trivial
    simp only [Indexed.cell] at write
    imod write $$ [$W $X] with ⟨W,X⟩
    imodintro
    iframe H M X
    iapply pad (m := put m s.field (s.storage m) (.num (n+1))) cell.runtime $$ W

theorem realize (lookup : Lookup p) : Accumulator.Advance p aShifted.key viewA := by
  intro γ m s n i k vs support range ordinary room
  change SupportsA m s at support
  dsimp only [viewA,Accumulator.concrete]
  apply Rule.inspect inspect
  intro cell
  refine Rule.lift (exit := .value (response n)) (out := after m s n)
    (stepRun lookup support cell range i k vs [0] (.ptr s.loc :: vs) rfl ordinary room) ?_
  dsimp only [Accumulator.result]
  iintro H
  imod update cell $$ H with ⟨W,X⟩
  imodintro
  iframe W X
  ipureintro
  exact ⟨rfl,rfl,next_bound range,preserve support (effects cell),effects cell⟩

def site : Option (Info × String) := do
  let .expr (.call i key _) ← Pair.Bindings.nodeAt Pair.clientBA 19 [1,0,0] | none
  return (i,key)

def advanceSite := (site.get (by rfl)).1

theorem callSite : site = some (advanceSite,aShifted.key) := rfl

/-- Match the comparison cut by converting its input layout only.
    All execution and ownership reasoning takes place on target memory. -/
theorem atSite (lookup : Lookup Pair.clientBA) (γ : GName) (vs : Stack) (k : Code)
    (support : Accumulator.Supports m s) (range : Bound n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ Pair.clientBA (.live (.invoke advanceSite aShifted.key [0] :: k)
        (.ptr s.loc :: vs) (a.action.memory m)) (a.action.memory m)
      (own γ s n) k vs
      (Accumulator.result viewA γ (a.action.memory m) s (next n)
        (response n) (fun j => n ≠ 10 ∧ j = s.member)) :=
  realize lookup γ _ s n advanceSite k vs (TransportSource.supportA support) range ordinary
    (by rw [Transport.Action.size]; exact room)

theorem advance (γ : GName) (vs : Stack) (k : Code)
    (support : Accumulator.Supports m s) (range : Bound n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ Pair.clientBA (.live (.invoke advanceSite aShifted.key [0] :: k)
        (.ptr s.loc :: vs) (a.action.memory m)) (a.action.memory m)
      (own γ s n) k vs
      (Accumulator.result viewA γ (a.action.memory m) s (next n)
        (response n) (fun j => n ≠ 10 ∧ j = s.member)) :=
  atSite lookupBA γ vs k support range ordinary room

#print axioms rejectPrefix
#print axioms lookupBA
#print axioms rejectBody
#print axioms inspect
#print axioms locate
#print axioms stepRun
#print axioms effects
#print axioms preserve
#print axioms pad
#print axioms update
#print axioms realize
#print axioms callSite
#print axioms atSite
#print axioms advance
end DirectA

import Transported
import PairBindings
import Theseus.Framework.ShiftLink

/-! Transport into the two executable translation units. The cut is a
    local invocation, after the caller has evaluated the arguments.
    Both the binding and the supplied call information come from the
    native import containing main. -/
noncomputable section
namespace LinkedShift
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open ShiftTest (a b)
open TransportSource (entry viewA getAB)
open Pair.Bindings (combinedAB combinedBA nodeAt)
open Iris Iris.BI
local bi (IProp CppGF)

theorem toBA : a.Checked Pair.a Pair.clientBA ShiftTest.advance 0 1 1 6 :=
  ShiftTest.mapA.link combinedBA.link

theorem toAB : b.Checked Pair.b Pair.clientAB ShiftTest.destroy 0 1 3 15 :=
  ShiftTest.mapB.link combinedAB.link

def call (p : Program) (path : List Nat) : Option (Info × String) := do
  let .expr (.call i key _) ← nodeAt p 19 path | none
  return (i,key)

def advanceSite := ((call Pair.clientBA [1,0,0]).get (by rfl)).1
def getSite := ((call Pair.clientAB [3,0]).get (by rfl)).1

theorem sites :
    call Pair.clientBA [1,0,0] = some (advanceSite,ShiftTest.aShifted.key) ∧
    call Pair.clientAB [3,0] = some (getSite,getAB.key) ∧
    Pair.b.funcs.find? (·.name == getAB.key) = none :=
  ⟨rfl,rfl,rfl⟩

variable {m : Memory} {s : Accumulator.Site} {n : Int}
  {u : Unique.Site} {h : Unique.Holding}

theorem advance (γ : GName) (vs : Stack) (k : Code)
    (support : Accumulator.Supports m s) (range : Accumulator.Bound n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ Pair.clientBA (.live (.invoke advanceSite ShiftTest.aShifted.key [0] :: k)
        (.ptr s.loc :: vs) (a.action.memory m)) (a.action.memory m)
      (Accumulator.own γ s n) k vs
      (Accumulator.result viewA γ (a.action.memory m) s (Accumulator.next n)
        (Accumulator.response n) (fun j => n ≠ 10 ∧ j = s.member)) :=
  Transported.advance toBA γ advanceSite vs k support range ordinary room

theorem destroy (γ : GName) (vs : Stack) (k : Code)
    (support : OwnerDestroy.Supports m u (Unique.targetOf h))
    (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ Pair.clientAB (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) :: k)
        vs (b.action.memory m)) (b.action.memory m)
      (tickets γ (OwnerDestroy.resources u h)) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = entry u ∧
        Unique.Destroyed u (Unique.targetOf h) (b.action.memory m) out⌝)) :=
  Transported.destroy toAB γ vs k support room

theorem resume (γ : GName) (k : Code) (vs : Stack)
    (left : Accumulator.Supports m s) (right : OwnerDestroy.Supports m u (Unique.targetOf h))
    (bound : Accumulator.Bound n) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 2 ≤ 2^31) :
    Rule γ Pair.clientAB (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) ::
      .invoke getSite getAB.key [0] :: k) (.ptr s.loc :: vs) (b.action.memory m)) (b.action.memory m)
      iprop(tickets γ (OwnerDestroy.resources u h) ∗ Accumulator.own γ s n) k vs
      (Transported.resumePost γ s u h n (b.action.memory m)) :=
  Transported.resume toAB (TransportSource.getLinked combinedAB.link)
    γ getSite k vs left right bound ordinary room

open TransportWitness

theorem seven (k : Code) (vs : Stack) (ordinary : Object.Ordinary k) :
    ⊢ |==> ∃ γ, heap γ (target 7) ∗
      (tickets γ (OwnerDestroy.resources receiver held) ∗ Accumulator.own γ total 7) ∗
      ⌜Rule γ Pair.clientAB (.live (.destroy ShiftTest.bShifted.key (.loc receiver.loc) ::
        .invoke getSite getAB.key [0] :: k) (.ptr total.loc :: vs) (target 7)) (target 7)
        iprop(tickets γ (OwnerDestroy.resources receiver held) ∗ Accumulator.own γ total 7)
        k vs (Transported.resumePost γ total receiver held 7 (target 7))⌝ :=
  Transported.seven toAB (TransportSource.getLinked combinedAB.link) getSite k vs ordinary

/-- A changed field ID fails even with the same method key and type. -/
theorem rejectAlias :
    ¬Transport.Realization ({a with new := a.old} : Transport.Shift).action
        Pair.a Pair.clientBA ShiftTest.advance := by
  intro bad
  have mismatch := congrArg (fun rs => (rs.head?.bind fun r => r.fields.head?).map Param.id)
    bad.shifted
  exact ShiftTest.bothMoved.1 (Option.some.inj mismatch.symm)

theorem rejectLostDelete :
    ¬Transport.Realization b.action Pair.b Pair.clientAB {ShiftTest.destroy with mapped := .skip} := by
  intro bad
  have impossible : Instr.exec ShiftTest.destroy.mapped = .exec .skip :=
    toAB.body.symm.trans bad.body
  cases impossible

#print axioms toAB
#print axioms toBA
#print axioms sites
#print axioms advance
#print axioms destroy
#print axioms resume
#print axioms seven
#print axioms rejectAlias
#print axioms rejectLostDelete
end LinkedShift

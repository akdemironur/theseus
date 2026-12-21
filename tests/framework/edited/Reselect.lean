import AccumulatorMethods
import Transported
import ClientAB
import Theseus.Framework.ShiftLink

/-! Local, assembled header and executable selections after the
commutation. This worker cannot see old A or an execution witness. -/
noncomputable section
namespace Edited
open Theseus Theseus.Logic Theseus.Framework Theseus.Logic.Indexed Theseus.Library
open ShiftTest (b)
open Iris Iris.BI
local bi (IProp CppGF)

def assembled := cpp_select%
  (select Pair.ab_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def current := cpp_select%
  (select Pair.clientAB_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def fieldAB := cpp_select% (field Pair.ab_declarations "Accumulator" "value")
def fieldClient := cpp_select% (field Pair.clientAB_declarations "Accumulator" "value")

def readSite {p : Program} (d : Definition p) (path : List Nat) : Option (String × String) := do
  let .expr (.member i _ key) ← (Occurrence.Node.stmt d.fn.body).atPath path | none
  return (key,i.atLoc)

def moved := [0,1,0,1,1,0]
def stale := [0,1,0,1,0,0]
def place := "examples/deterministic/a/accumulator.hpp:12:17"

theorem reselected :
    Pair.ab.funcs[1]? = some assembled.fn ∧ Pair.clientAB.funcs[1]? = some current.fn ∧
    Accumulator.advanceDef.fn = assembled.fn ∧ assembled.fn = current.fn ∧
    Accumulator.valueDef.field = fieldAB.field ∧ fieldAB.field = fieldClient.field ∧
    readSite Accumulator.advanceDef moved = some (Accumulator.valueDef.field.id,place) ∧
    readSite assembled moved = some (fieldAB.field.id,place) ∧
    readSite current moved = some (fieldClient.field.id,place) ∧
    readSite Accumulator.advanceDef stale = none ∧ readSite assembled stale = none ∧
    readSite current stale = none := by
  repeat' first | constructor | rfl

theorem localLink : Header.Linked Pair.a Pair.clientAB := by
  constructor <;> first | rfl | decide +kernel

theorem link : Header.Linked Pair.ab Pair.clientAB := by
  constructor <;> first | rfl | decide +kernel

theorem localRule : Accumulator.Advance Pair.a current.key Accumulator.concrete :=
  Accumulator.spec.advance

theorem linkedRule : Accumulator.Spec Pair.clientAB current.key Accumulator.getDef.key
    Accumulator.concrete :=
  Accumulator.Client.Single.spec localLink

theorem movedB : b.Checked Pair.b Pair.clientAB ShiftTest.destroy 0 1 3 15 :=
  ShiftTest.mapB.link link

variable {m : Memory} {s : Accumulator.Site} {n : Int}
  {u : Unique.Site} {h : Unique.Holding}

theorem releaseB (γ : GName) (vs : Stack) (k : Code)
    (support : OwnerDestroy.Supports m u (Unique.targetOf h))
    (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ Pair.clientAB (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) :: k)
        vs (b.action.memory m)) (b.action.memory m)
      (tickets γ (OwnerDestroy.resources u h)) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = TransportSource.entry u ∧
        Unique.Destroyed u (Unique.targetOf h) (b.action.memory m) out⌝)) :=
  Transported.destroy movedB γ vs k support room

theorem resumeA (γ : GName) (i : Info) (k : Code) (vs : Stack)
    (left : Accumulator.Supports m s) (right : OwnerDestroy.Supports m u (Unique.targetOf h))
    (bound : Accumulator.Bound n) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 2 ≤ 2^31) :
    Rule γ Pair.clientAB (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) ::
      .invoke i Accumulator.getDef.key [0] :: k) (.ptr s.loc :: vs) (b.action.memory m))
      (b.action.memory m)
      iprop(tickets γ (OwnerDestroy.resources u h) ∗ Accumulator.own γ s n) k vs
      (Transported.resumePost γ s u h n (b.action.memory m)) :=
  Transported.resume movedB linkedRule.get γ i k vs left right bound ordinary room

end Edited

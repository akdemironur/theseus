import AdvanceRegion
import DestroyRegion
import TransportWitness

/-! Closed applications of one transport theorem. The two native shifts
    use opposite include orders. Neither interface exposes a region,
    transition premise, target arithmetic or lifetime law. -/
noncomputable section
namespace Transported
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open Theseus.Framework.Transport (Region)
open ShiftTest (a b)
open TransportSource (entry viewA getAB)
open Iris Iris.BI
local bi (IProp CppGF)

variable {dst : Program} {m : Memory} {s : Accumulator.Site} {n : Int}
  {u : Unique.Site} {h : Unique.Holding}

theorem advance (move : a.Checked Pair.a dst ShiftTest.advance 0 1 1 6)
    (γ : GName) (i : Info) (vs : Stack) (k : Code)
    (support : Accumulator.Supports m s) (range : Accumulator.Bound n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ dst (.live (.invoke i ShiftTest.aShifted.key [0] :: k)
        (.ptr s.loc :: vs) (a.action.memory m)) (a.action.memory m)
      (Accumulator.own γ s n) k vs
      (Accumulator.result viewA γ (a.action.memory m) s (Accumulator.next n)
        (Accumulator.response n) (fun j => n ≠ 10 ∧ j = s.member)) :=
  TransportSource.publicA move γ i vs k support range ordinary room
    (fun ready => AdvanceRegion.enters ready room i k vs) Region.closed Region.embeds

theorem destroy (move : b.Checked Pair.b dst ShiftTest.destroy 0 1 3 15)
    (γ : GName) (vs : Stack) (k : Code)
    (support : OwnerDestroy.Supports m u (Unique.targetOf h))
    (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ dst (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) :: k)
        vs (b.action.memory m)) (b.action.memory m)
      (tickets γ (OwnerDestroy.resources u h)) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = entry u ∧
        Unique.Destroyed u (Unique.targetOf h) (b.action.memory m) out⌝)) :=
  TransportSource.publicB move γ vs k support room (fun ready => DestroyRegion.enters ready room k vs)
    Region.closed Region.embeds

def resumePost (γ : GName) (s : Accumulator.Site) (u : Unique.Site)
    (h : Unique.Holding) (n : Int) (m : Memory) : Ensures :=
  fun e out ev => iprop(⌜e = .value (.num n) ∧ ev = entry u ∧ Accumulator.Supports out s ∧
    out.blocks.size = m.blocks.size + 2 ∧
    ∃ mid, Unique.Destroyed u (Unique.targetOf h) m mid ∧
      Changes mid out 1 (fun _ => False)⌝ ∗ Accumulator.own γ s n)

theorem resume (move : b.Checked Pair.b dst ShiftTest.destroy 0 1 3 15)
    (get : Accumulator.Get dst getAB.key Accumulator.concrete)
    (γ : GName) (i : Info) (k : Code) (vs : Stack)
    (left : Accumulator.Supports m s) (right : OwnerDestroy.Supports m u (Unique.targetOf h))
    (bound : Accumulator.Bound n) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 2 ≤ 2^31) :
    Rule γ dst (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) ::
      .invoke i getAB.key [0] :: k) (.ptr s.loc :: vs) (b.action.memory m)) (b.action.memory m)
      iprop(tickets γ (OwnerDestroy.resources u h) ∗ Accumulator.own γ s n) k vs
      (resumePost γ s u h n (b.action.memory m)) :=
  TransportSource.destroyThenGet move get γ i k vs left right bound ordinary room
    (fun ready => DestroyRegion.enters ready (by omega) (.invoke i getAB.key [0] :: k)
      (.ptr s.loc :: vs)) Region.closed Region.embeds

open TransportWitness

/-- The local ownership state is inhabited. The destructor consumes a
    real allocation. The observer following it reads the live A cell. -/
theorem seven (move : b.Checked Pair.b dst ShiftTest.destroy 0 1 3 15)
    (get : Accumulator.Get dst getAB.key Accumulator.concrete)
    (i : Info) (k : Code) (vs : Stack) (ordinary : Object.Ordinary k) :
    ⊢ |==> ∃ γ, heap γ (target 7) ∗
      (tickets γ (OwnerDestroy.resources receiver held) ∗ Accumulator.own γ total 7) ∗
      ⌜Rule γ dst (.live (.destroy ShiftTest.bShifted.key (.loc receiver.loc) ::
        .invoke i getAB.key [0] :: k) (.ptr total.loc :: vs) (target 7)) (target 7)
        iprop(tickets γ (OwnerDestroy.resources receiver held) ∗ Accumulator.own γ total 7)
        k vs (resumePost γ total receiver held 7 (target 7))⌝ := by
  imod freshAB 7 with ⟨%γ,W,P⟩
  imodintro
  iexists γ
  iframe W P
  ipureintro
  exact resume move get γ i k vs (supportA 7) (supportB 7) controls.1 ordinary (room 7)

#print axioms advance
#print axioms destroy
#print axioms resume
#print axioms seven
end Transported

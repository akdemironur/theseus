import Theseus.Framework.SpecCheckMode
import Theseus.Library.Unique.ClientEntry

namespace TransferCheck
open Theseus Logic Framework Framework.SpecCheck Library.Unique AllocationTrace

structure Input where
  initialCredit : Int
  singleSlots : Nat

structure Reply where
  code : Int
  reclaimed : Bool

def transfer : Contract Input Reply where
  intended x := x.initialCredit = 42
  resources x := x.singleSlots = 1 ∧ Fits x.initialCredit
  pre x := 0 ≤ x.initialCredit
  feasible x y := Fits y.code ∧ (y.reclaimed = false → 1 ≤ x.singleSlots)
  post x y := y.code = x.initialCredit ∧ y.reclaimed = true
  observe _ y := y.code = 42 ∧ y.reclaimed = true

def retained := { transfer with post := fun x y =>
  y.code = x.initialCredit ∧ y.reclaimed = false }

def unchecked := { transfer with post := fun x y => y.code = x.initialCredit }

/-- Reclamation is observed at the last live inventory. A release must
    be of exactly the single int acquired by this program. -/
def events (r : Reply) (w : List Event) : Prop :=
  ∃ a : Nat, let t : Token := ⟨a,false,1⟩
             w = if r.reclaimed then [.acquire t,.release t,.boundary []]
               else [.acquire t,.boundary [t]]

def source : SpecCheck.Source Input Reply where
  program := programA
  selected := cpp_select% (definition programA "main")
  index := 1
  bound x := Caller.EntryA programA (Caller.source "examples/library/unique_a.cpp")
    x.initialCredit
  result := Reply.code
  history := events

def start : Input := ⟨42,1⟩
def done : Reply := ⟨42,true⟩
def leak : Reply := ⟨42,false⟩

cpp_check_spec missesLeak on source against unchecked checks (.permission start leak) :=
  by cpp_spec [unchecked,transfer,start,leak,Fits]

theorem noRoom : ¬transfer.Legal ⟨42,0⟩ := by cpp_spec [transfer,Fits]

theorem wrongRelease (a b : Nat) (h : a ≠ b) :
    ¬events done [.acquire ⟨a,false,1⟩,.release ⟨b,false,1⟩,.boundary []] := by
  simp [events,done]
  grind

end TransferCheck

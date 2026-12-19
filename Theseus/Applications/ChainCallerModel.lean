import Theseus.Framework.Automatic.Cut
import Theseus.Library.IntList.Contract
import Theseus.Library.ScalarExit

/-! Client-side model. The key of a list is its declaration, each node
owns three consecutive blocks, and outputs own a single scalar slot. -/
noncomputable section
namespace Theseus.Applications.Lists
open Logic Logic.Indexed Library Library.IntList Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

inductive Binding where
  | chain (s : Site) (nodes : List Node)
  | output (id : String) (j : Nat) (x : Int)

variable {V : View} {p : Program} {m mid out : Memory} {s : Site} {xs : List Node}
  {n j z : Nat} {x y old : Int} {i l o t : Info} {id arg pos : String} {e : Expr}
  {γ : GName} {rest : List Scope} {k : Code} {vs : Stack} {us ws rs : List Binding}

def payload (xs : List Node) : List Nat :=
  xs.flatMap fun n => [n.root,n.root+1,n.root+2]

theorem payload_iff : j ∈ payload xs ↔ inside xs j := by
  simp only [payload,List.mem_flatMap,inside]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  simp [Node.owns]
  omega

structure Cell (m : Memory) (j : Nat) : Prop where
  live : ∃ b, m.blocks[j]? = some (some b) ∧ ScalarExit.Simple b
  zero : m.blocks[0]? = some none
  runtime : m.constantFloor = none

theorem Cell.nz (cell : Cell m j) : j ≠ 0 := by
  obtain ⟨_,alive,_⟩ := cell.live
  rintro rfl
  cases alive.symm.trans cell.zero

def output (γ : GName) (j : Nat) (x : Int) : Assertion := iprop(
  owner γ j .auto .int 1 ∗ integer γ ⟨j,0⟩ 0 x)

namespace Binding

def name : Binding → String
  | .chain s _ => s.id
  | .output id .. => id

def root : Binding → Nat
  | .chain s _ => s.root
  | .output _ j _ => j

def owned : Binding → List Nat
  | .chain s xs => s.root :: (s.root+1) :: payload xs
  | .output _ j _ => [j]

theorem owns : j ∈ (chain s xs).owned ↔ footprint s xs j := by
  simp only [owned,List.mem_cons,payload_iff,footprint,Site.owns]
  rw [← or_assoc]
  exact or_congr (by omega) Iff.rfl

theorem contains (a : Binding) : a.root ∈ a.owned := by
  cases a <;> exact .head _

def valid (V : View) (m : Memory) : Binding → Prop
  | .chain s xs => V.live m s xs
  | .output _ j _ => Cell m j

theorem active {a : Binding} (h : valid V m a) :
    ∃ b, m.blocks[a.root]? = some (some b) ∧ b.phase = .live := by
  cases a with
  | chain => exact V.active h
  | output _ j _ =>
    obtain ⟨b,live,ok⟩ := (show Cell m j from h).live
    exact ⟨b,live,ok.2.2.1⟩

theorem present {a : Binding} (h : valid V m a) (mem : j ∈ a.owned) :
    ∃ b, m.blocks[j]? = some (some b) := by
  cases a with
  | chain => exact V.present h (owns.mp mem)
  | output _ t _ =>
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨b,live,_⟩ := (show Cell m j from h).live
    exact ⟨b,live⟩

theorem keep {a : Binding} (h : valid V m a)
    (same : ∀ j ∈ a.owned, out.blocks[j]? = m.blocks[j]?)
    (zero : out.blocks[0]? = some none) (rt : out.constantFloor = none) :
    valid V out a := by
  cases a with
  | chain => exact V.frame h (fun j w => same j (owns.mpr w)) zero rt
  | output _ j _ =>
    obtain ⟨b,live,ok⟩ := (show Cell m j from h).live
    exact ⟨⟨b,(same j (.head _)).trans live,ok⟩,zero,rt⟩

end Binding

def table (V : View) : Table Binding where
  id := Binding.name
  root := Binding.root
  owned := Binding.owned
  dtor a := match a with
    | .chain .. => some dtorName
    | .output .. => none
  resource γ a := match a with
    | .chain s xs => V.own γ s xs
    | .output _ j x => output γ j x
  valid := Binding.valid V
  cost a := match a with
    | .chain _ xs => 2 + xs.length
    | .output .. => 0
  contains := Binding.contains
  active := Binding.active
  present := Binding.present
  keep := Binding.keep

abbrev Focus := Edit Binding.name

end Theseus.Applications.Lists

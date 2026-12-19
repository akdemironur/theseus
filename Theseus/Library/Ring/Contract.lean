import Theseus.Library.Ring.Public
import Theseus.Logic.Invocation

/-! Abstract contracts for operations on an existing borrowed range.
The concrete field and cell predicates are private to the implementation. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure View where
  live : Site → Nat → Memory → Prop
  own : Site → Nat → GName → List Int → Assertion
  address : ∀ {s n m}, live s n m → m.address (.loc s.loc) = .ok (.ptr s.loc)
  range : ∀ {s n m}, live s n m → Range m s.base n
  capacity : ∀ {s n m}, live s n m → 0 < n ∧ n ≤ 2^32
  extend : ∀ {s n m out}, live s n m →
    (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) →
    out.constantFloor = none → live s n out

def pushCost (n : Nat) (xs : List Int) := if xs.length = n then 18 else 11

def pushEvents (m : Memory) (n : Nat) (xs : List Int) : Logic.Word :=
  if xs.length = n then
    [.adopted ⟨⟨m.blocks.size+6,0⟩,0,""⟩,.adopted ⟨⟨m.blocks.size+14,0⟩,0,""⟩]
  else [.adopted ⟨⟨m.blocks.size+7,0⟩,0,""⟩]

def pushWrites (s : Site) (n : Nat) (xs : List Int) (j : Nat) : Prop :=
  j = s.base.block ∨ j = if xs.length = n then s.front.block else s.used.block

def View.afterPush (V : View) (s : Site) (n : Nat) (γ : GName) (xs : List Int)
    (d : Addr) (g : Nat) (x : Int) (m : Memory) : Ensures :=
  fun e out ev => iprop(⌜e = .value .unit ∧ ev = pushEvents m n xs ∧ V.live s n out ∧
    Changes m out (pushCost n xs) (pushWrites s n xs)⌝ ∗
      V.own s n γ (Model.window n xs x) ∗ integer γ d g x)

def Push (p : Program) (V : View) (form : Overload) : Prop :=
  ∀ s n xs d g x γ m k vs, V.live s n m → s.outside d → Object.Ordinary k →
    m.blocks.size + pushCost n xs ≤ 2^31 →
    Invocation γ p form.name [.ptr s.loc,.loc d] m iprop(V.own s n γ xs ∗ integer γ d g x)
      k vs (V.afterPush s n γ xs d g x m)

def Pop.events (m : Memory) : Logic.Word := [.adopted ⟨⟨m.blocks.size+7,0⟩,0,""⟩]

def popWrites (s : Site) (j : Nat) : Prop :=
  j = s.front.block ∨ j = s.used.block

def View.afterPop (V : View) (s : Site) (n : Nat) (γ : GName) (x : Int)
    (xs : List Int) (m : Memory) : Ensures :=
  fun e out ev => iprop(⌜e = .value (.num x) ∧ ev = Pop.events m ∧ V.live s n out ∧
    Changes m out 12 (popWrites s)⌝ ∗ V.own s n γ xs)

def Remove (p : Program) (V : View) : Prop :=
  ∀ s n x xs γ m k vs, V.live s n m → Object.Ordinary k → m.blocks.size + 12 ≤ 2^31 →
    Invocation γ p popFrontName [.ptr s.loc] m (V.own s n γ (x :: xs))
      k vs (V.afterPop s n γ x xs m)

inductive Query
  | used
  | limit
  | empty
  | full

def Query.name : Query → String
  | .used => sizeName
  | .limit => capacityName
  | .empty => emptyName
  | .full => fullName

def Query.answer (n len : Nat) : Query → Value
  | .used => .num len
  | .limit => .num n
  | .empty => boolean ((len : Int) == 0)
  | .full => boolean ((len : Int) == (n : Int))

def View.afterQuery (V : View) (s : Site) (n : Nat) (γ : GName) (xs : List Int)
    (op : Query) (m : Memory) : Ensures :=
  fun e out ev => iprop(⌜e = .value (op.answer n xs.length) ∧ ev = [] ∧ V.live s n out ∧
    Changes m out 1 (fun _ => False)⌝ ∗ V.own s n γ xs)

def Observe (p : Program) (V : View) (op : Query) : Prop :=
  ∀ s n xs γ m k vs, V.live s n m → Object.Ordinary k → m.blocks.size + 1 ≤ 2^31 →
    Invocation γ p op.name [.ptr s.loc] m (V.own s n γ xs)
      k vs (V.afterQuery s n γ xs op m)

structure Operations (p : Program) (V : View) : Prop where
  query : ∀ op, Observe p V op
  push : ∀ form, Push p V form
  pop : Remove p V

end Theseus.Library.Ring

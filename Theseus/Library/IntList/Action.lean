import Theseus.Library.IntList.Model
import Theseus.Logic.Invocation

/-! The public state is an ordered sequence of identified nodes.
The value projection supports clients with no interest in identities.
The append-only storage cost includes receiver and iteration locals. -/
noncomputable section
namespace Theseus.Library.IntList
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def values (xs : List Node) : List Int := xs.map Node.value

inductive Action where
  | empty
  | push (x : Int)
  | pop (a : Addr) (generation : Nat) (old : Int)
  | reverse
  | clear

namespace Action

def name : Action → String
  | .empty => emptyName
  | .push _ => pushName
  | .pop .. => popName
  | .reverse => reverseName
  | .clear => clearName

def args (action : Action) (s : Site) : Stack :=
  .ptr s.loc :: match action with
    | .push x => [.num x]
    | .pop a _ _ => [.loc a]
    | _ => []

def valid (action : Action) (s : Site) (xs : List Node) : Prop :=
  match action with
  | .push x => Fits x
  | .pop a _ _ => ¬footprint s xs a.block
  | _ => True

def next (action : Action) (m : Memory) (xs : List Node) : List Node :=
  match action with
  | .empty => xs
  | .push x => ⟨m.blocks.size+2,x⟩ :: xs
  | .pop .. => xs.tail
  | .reverse => xs.reverse
  | .clear => []

def update (action : Action) (xs : List Int) : List Int :=
  match action with
  | .empty => xs
  | .push x => x :: xs
  | .pop .. => xs.tail
  | .reverse => xs.reverse
  | .clear => []

theorem refinement (action : Action) (m : Memory) (xs : List Node) :
    values (action.next m xs) = action.update (values xs) := by
  cases action <;> simp [values,next,update]

def result (action : Action) (xs : List Node) : Value :=
  match action with
  | .empty => boolean xs.isEmpty
  | .pop .. => boolean (!xs.isEmpty)
  | _ => .unit

def cost (action : Action) (xs : List Node) : Nat :=
  match action with
  | .empty => 1
  | .push _ => 8
  | .pop .. => if xs.isEmpty then 1 else 2
  | .reverse => xs.length + 2
  | .clear => xs.length + 1

def input (action : Action) (γ : GName) : Assertion :=
  match action with
  | .pop a g old => integer γ a g old
  | _ => iprop(emp)

def output (action : Action) (γ : GName) (xs : List Node) : Assertion :=
  match action with
  | .pop a g old => integer γ a g ((values xs).headD old)
  | _ => iprop(emp)

def extra (action : Action) (j : Nat) : Prop :=
  match action with
  | .pop a _ _ => j = a.block
  | _ => False

def reclaimed (action : Action) (xs : List Node) (j : Nat) : Prop :=
  match action,xs with
  | .pop .., n::_ => n.owns j
  | .clear,_ => inside xs j
  | _,_ => False

theorem source {action : Action} {m : Memory} {xs : List Node} {j : Nat}
    (own : inside (action.next m xs) j) : inside xs j ∨ m.blocks.size ≤ j := by
  cases action with
  | empty => exact .inl own
  | push x =>
    rcases inside_cons.mp own with fresh|old
    · exact .inr (Nat.le_trans (Nat.le_add_right _ 2) fresh.1)
    · exact .inl old
  | pop =>
    cases xs with
    | nil => exact (inside_nil own).elim
    | cons _ _ => exact .inl (inside_cons.mpr (.inr own))
  | reverse => exact .inl (inside_reverse.mp own)
  | clear => exact (inside_nil own).elim

end Action

def DynamicAt (m : Memory) (j : Nat) (arr : Bool) :=
  ∃ b, m.blocks[j]? = some (some b) ∧ b.storage = .dynamic arr

structure View where
  live : Memory → Site → List Node → Prop
  own : GName → Site → List Node → Assertion
  address : ∀ {m s xs}, live m s xs → m.address (.loc s.loc) = .ok (.ptr s.loc)
  active : ∀ {m s xs}, live m s xs →
    ∃ b, m.blocks[s.root]? = some (some b) ∧ b.phase = .live
  present : ∀ {m s xs j}, live m s xs → footprint s xs j →
    ∃ b, m.blocks[j]? = some (some b)
  dynamic : ∀ {m s xs j arr}, live m s xs → footprint s xs j →
    (DynamicAt m j arr ↔ arr = false ∧ ∃ n ∈ xs, n.root = j)
  frame : ∀ {m out s xs}, live m s xs →
    (∀ j, footprint s xs j → out.blocks[j]? = m.blocks[j]?) →
    out.blocks[0]? = some none → out.constantFloor = none → live out s xs
  guard : ∀ {m s xs}, live m s xs → m.blocks[0]? = some none
  runtime : ∀ {m s xs}, live m s xs → m.constantFloor = none
  disjoint : ∀ {γ s xs t ys}, own γ s xs ∗ own γ t ys ⊢
    ⌜∀ j, footprint s xs j → ¬footprint t ys j⌝

structure Effect (m out : Memory) (s : Site) (xs : List Node) (action : Action) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + action.cost xs
  same : ∀ j, j < m.blocks.size → ¬footprint s xs j → ¬action.extra j → out.blocks[j]? = m.blocks[j]?
  freed : ∀ j, action.reclaimed xs j → out.blocks[j]? = some none
  retired : ∀ j, m.blocks.size ≤ j → j < out.blocks.size →
    ¬inside (action.next m xs) j → out.blocks[j]? = some none
  shape : ∀ (j : Nat) b, m.blocks[j]? = some (some b) → ¬action.reclaimed xs j →
    ∃ cells, out.blocks[j]? = some (some {b with cells})
  dead : ∀ j : Nat, m.blocks[j]? = some none → out.blocks[j]? = some none

def post (V : View) (γ : GName) (m : Memory) (s : Site) (xs : List Node)
    (action : Action) : Ensures := fun e out ev => iprop(
      ⌜e = .value (action.result xs) ∧ ev = [] ∧ V.live out s (action.next m xs) ∧
        Effect m out s xs action⌝ ∗ V.own γ s (action.next m xs) ∗ action.output γ xs)

def Invoke (p : Program) (V : View) : Prop :=
  ∀ (action : Action) γ m s xs k vs, Object.Ordinary k → V.live m s xs → action.valid s xs →
    m.blocks.size + action.cost xs ≤ 2^31 →
    Invocation γ p action.name (action.args s) m iprop(V.own γ s xs ∗ action.input γ)
      k vs (post V γ m s xs action)

end Theseus.Library.IntList

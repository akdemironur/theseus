import Theseus.Framework.DispatchMode
import tests.framework.pure.SaturateSites
import Theseus.Library.Queue.Updates
import Theseus.Logic.Subscript

/-! The dispatcher sees only local pure leaves. The queue write and the
reversal step are obtained from the imported operations and existing
source rules. A frame in the same block needs the actual index inequality. -/
namespace Theseus.Tests.Dispatched
open Framework Dispatch Logic Logic.Indexed Library.Circular Library.Queue PureSites Islands

theorem advanceHead : Advance := by
  intro n positive h i
  unfold slot
  cpp_pure [positive]

theorem pop {p : Program} {m : Memory} {s : Site} {q : Buffer Int} {n : Nat}
    {x : Int} {xs : List Int} (link : Header.Linked library p) (inside : Inside m s q)
    (rep : Represents q n (x::xs)) (limit : n ≤ 1073741824) : Pop.VC p m q n xs :=
  Pop.checked advanceHead link inside rep limit

theorem bounds : Bound := by
  intro n h i head count cap
  constructor
  · cpp_pure [head,count,cap]
  · cpp_pure [head,count]

theorem queueSpec {p : Program} {s : Site} {m : Memory} {q : Buffer Int}
    {n : Nat} {xs : List Int} (link : Header.Linked library p)
    (inside : Inside m s q) (rep : Represents q n xs) (limit : n ≤ 1073741824) :
    QueueVC p m q :=
  queue bounds link inside rep limit

def tailAddr (s : Site) (q : Buffer Int) := s.cell (slot q.capacity q.head q.count)

structure FillResult (p : Program) (m : Memory) (s : Site) (q : Buffer Int)
    (b : Block) (x : Int) : Prop where
  selected : p.funcs.find? (·.name == pushName) = some Library.Queue.Source.push
  executed : Exec p Library.Queue.Source.fill m (fill m s q b x)
  address : (advance s.base (slot q.capacity q.head q.count)).block = s.base.block
  index : (advance s.base (slot q.capacity q.head q.count)).index =
    s.base.index + slot q.capacity q.head q.count
  value : Value.loc (advance s.base (slot q.capacity q.head q.count)) = Value.loc (tailAddr s q)
  turn : slot q.capacity q.head q.count =
    if q.head+q.count < q.capacity then q.head+q.count else q.head+q.count-q.capacity
  commit : (fill m s q b x).blocks[(tailAddr s q).block]? =
    some (some {b with cells := b.cells.insert (tailAddr s q).index (.num x)})
  hit : (b.cells.insert (tailAddr s q).index (.num x)).getD (tailAddr s q).index b.fill = .num x
  sameBlock : ∀ j, (tailAddr s q).index ≠ j →
    (b.cells.insert (tailAddr s q).index (.num x)).getD j b.fill = b.cells.getD j b.fill
  frame : ∀ j, (tailAddr s q).block ≠ j → (fill m s q b x).blocks[j]? = m.blocks[j]?

theorem push {p : Program} {m : Memory} {s : Site} {q : Buffer Int} {n g : Nat}
    {xs : List Int} {x y : Int} {b : Block}
    (link : Header.Linked library p) (inside : Inside m s q) (rep : Represents q n xs)
    (limit : n ≤ 1073741824) (room : xs.length < n)
    (value : Eval p (Library.Queue.Source.readVar "15:39" "d6") m (.num x) m)
    (cell : Slot m (tailAddr s q) b g .int .live (.num y)) (scalar : b.elements = none) :
    FillResult p m s q b x := by
  have head : q.head < q.capacity := by rw [rep.capacity]; exact rep.head
  have count : q.count < q.capacity := by rw [rep.count,rep.capacity]; exact room
  have present := (Array.getElem?_eq_some_iff.mp cell.present).choose
  have base : (advance s.base (slot q.capacity q.head q.count)).block = s.base.block := by
    cpp_pure []
  have position : (advance s.base (slot q.capacity q.head q.count)).index =
      s.base.index + slot q.capacity q.head q.count := by cpp_pure []
  refine ⟨Library.Queue.Source.push_def link,?_,base,position,?_,?_,?_,?_,?_,?_⟩
  · exact Exec.discard (eval_assign value (eval_subscript (inside.read "15:5" .data)
      (tail bounds inside rep limit room) cell scalar) cell)
  · cpp_pure [base,position]
  · unfold slot
    cpp_pure [head,count]
  · change (put m (tailAddr s q) b (.num x)).blocks[(tailAddr s q).block]? = _
    cpp_pure [present]
  · cpp_pure []
  · intro j ne
    cpp_pure [ne]
  · intro j ne
    change (put m (tailAddr s q) b (.num x)).blocks[j]? = _
    cpp_pure [ne]

open Library.IntList

theorem progress : Reverse.Progress := by
  intro node todo done
  cpp_pure []

theorem reverse {p : Program} {m : Memory} {s : Library.IntList.Site} {node : Node}
    {todo done all : List Node} {holes : Nat} (link : Header.Linked Library.IntList.library p)
    (turn : Turn m s (node::todo) done) (space : m.blocks.size + 2 + holes < 2^31)
    (order : (node::todo).reverse ++ done = all.reverse) :
    Reverse.VC p m s node todo done all holes ∧
      union (support Node.owns (node::todo)) (support Node.owns done) =
      union (support Node.owns todo) (support Node.owns (node::done)) := by
  have head : disjoint (node.owns) (support Node.owns todo) :=
    (separated_cons.mp turn.pending.sep).1
  have rest : disjoint (support Node.owns (node::todo)) (support Node.owns done) := turn.apart
  have separated : disjoint (support Node.owns todo) (support Node.owns (node::done)) := by
    cpp_pure [head,rest]
  refine ⟨⟨Library.IntList.Source.reverse_def link,reverse_step turn space,turn.step,
    (progress node todo done).symm.trans order,?_,separated,?_⟩,?_⟩
  · cpp_pure []
  · rw [← order]
    exact Reverse.stitchReady progress turn
  · cpp_pure []

theorem reverseVC {p : Program} {m : Memory} {s : Library.IntList.Site} {node : Node}
    {todo done all : List Node} {holes : Nat} (link : Header.Linked Library.IntList.library p)
    (turn : Turn m s (node::todo) done) (space : m.blocks.size + 2 + holes < 2^31)
    (order : (node::todo).reverse ++ done = all.reverse) :
    Reverse.VC p m s node todo done all holes :=
  (reverse link turn space order).1

end Theseus.Tests.Dispatched

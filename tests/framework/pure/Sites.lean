import Theseus.Framework.Method
import Theseus.Library.Integral.Increment
import Theseus.Library.Integral.Adjustment
import Theseus.Library.Integral.IncrementProgram
import Theseus.Library.Integral.AdjustmentProgram
import Theseus.Library.Queue.Access
import Theseus.Logic.Int

/-! Shared native selectors and the boundary between the circular arithmetic and
the two source expressions in queue.hpp. Neither proof arm depends on the
specialized conversion applications or on Queue.Expressions. -/
namespace Theseus.Tests.PureSites
open Framework Logic Library.Integral

theorem referenceLink : Header.Linked increment incrementProgram := by
  constructor <;> first | rfl | decide

theorem methodLink : Header.Linked adjustment adjustmentProgram := by
  constructor <;> first | rfl | decide

def operation := cpp_select% (select adjustment_declarations (.method "Offset" "adjust"))
def amount := cpp_select% (field adjustment_declarations "Offset" "difference")

open Library.Queue Library.Circular

/-- At most one subtraction under the actual sum bound. The index may equal
capacity, which matters for a singleton queue at the advancing-head site. -/
def Bound := ∀ {n h i : Nat}, h < n → i ≤ n → n ≤ 1073741824 →
  h+i ≤ 2147483647 ∧ h+i < 2*n

structure IndexVC (n h i : Nat) : Prop where
  plus : integerOp .int "+" h i = .ok (.num ↑(h+i))
  rem : integerOp .int "%" ↑(h+i) n = .ok (.num ↑(slot n h i))
  live : slot n h i < n
  once : slot n h i = if h+i < n then h+i else h+i-n

theorem indexVC (proof : Bound) {h i n : Nat}
    (head : h < n) (fits : i ≤ n) (cap : n ≤ 1073741824) :
    IndexVC n h i := by
  obtain ⟨safe,turn⟩ := proof head fits cap
  have positive : 0 < n := Nat.zero_lt_of_lt head
  refine ⟨?_,?_,Nat.mod_lt _ positive,?_⟩
  · rw [Int.natCast_add]
    exact arithmetic_int (by unfold Fits; omega)
  · have nz : (n : Int) ≠ 0 := by omega
    have quot : arithmetic .int ((↑(h+i) : Int).tdiv n) = .ok (.num ↑((h+i)/n)) := by
      rw [← Int.ofNat_tdiv]
      apply arithmetic_int
      have := Nat.div_le_self (h+i) n
      have := Nat.zero_le ((h+i) / n)
      unfold Fits
      omega
    simp only [integerOp, beq_iff_eq, nz, ite_false, quot, Int.ofNat_tmod, slot]
    rfl
  · unfold slot
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

variable {p : Program} {s : Site} {m : Memory} {q : Buffer Int}
  {xs : List Int} {n : Nat}

theorem tail (proof : Bound) (inside : Inside m s q) (rep : Represents q n xs)
    (limit : n ≤ 1073741824) (room : xs.length < n) :
    Eval p Library.Queue.Source.tail m (.num (slot q.capacity q.head q.count)) m := by
  have vc := indexVC proof (rep.capacity.symm ▸ rep.head : q.head < q.capacity)
    (show q.count ≤ q.capacity by rw [rep.count,rep.capacity]; exact (Nat.le_of_lt room))
    (by rw [rep.capacity]; exact limit)
  refine Eval.binary (x := ↑(q.head+q.count)) (y := q.capacity)
    (Eval.binary (x := q.head) (y := q.count)
      (inside.read "15:11" .head) (inside.read "15:18" .count) rfl rfl rfl ?_)
    (inside.read "15:27" .capacity) rfl rfl rfl ?_
  · change (integerOp .int "+" q.head q.count).bind (fun z => Except.ok (m,z)) = _
    rw [vc.plus]; rfl
  · change (integerOp .int "%" ↑(q.head+q.count) q.capacity).bind (fun z => Except.ok (m,z)) = _
    rw [vc.rem]; rfl

theorem nextHead (proof : Bound) (inside : Inside m s q) (rep : Represents q n xs)
    (limit : n ≤ 1073741824) :
    Eval p Library.Queue.Source.nextHead m (.num q.advance.head) m := by
  have vc := indexVC proof (rep.capacity.symm ▸ rep.head : q.head < q.capacity)
    (show 1 ≤ q.capacity by rw [rep.capacity]; exact rep.positive)
    (by rw [rep.capacity]; exact limit)
  have one : Eval p (.lit (Library.Queue.Source.info "23:20") 1) m (.num 1) m := Eval.lit
  refine Eval.binary (x := ↑(q.head+1)) (y := q.capacity)
    (Eval.binary (x := q.head) (y := 1) (inside.read "23:13" .head) one rfl rfl rfl ?_)
    (inside.read "23:25" .capacity) rfl rfl rfl ?_
  · change (integerOp .int "+" q.head (↑(1:Nat) : Int)).bind (fun z => Except.ok (m,z)) = _
    rw [vc.plus]; rfl
  · change (integerOp .int "%" ↑(q.head+1) q.capacity).bind (fun z => Except.ok (m,z)) = _
    rw [vc.rem]; rfl

/-- Both complete expression judgments are connected to the bodies by the
actual lookup equations. The decrement is justified only on the taken path. -/
def QueueVC (p : Program) (m : Memory) (q : Buffer Int) :=
  p.funcs.find? (·.name == pushName) = some Library.Queue.Source.push ∧
  p.funcs.find? (·.name == popName) = some Library.Queue.Source.pop ∧
  (q.count < q.capacity →
    Eval p Library.Queue.Source.tail m (.num (slot q.capacity q.head q.count)) m ∧
    IndexVC q.capacity q.head q.count ∧
    integerOp .int "+" q.count 1 = .ok (.num ↑(q.count+1))) ∧
  (0 < q.count →
    Eval p Library.Queue.Source.nextHead m (.num q.advance.head) m ∧
    IndexVC q.capacity q.head 1 ∧
    integerOp .int "-" q.count 1 = .ok (.num ↑(q.count-1)))

theorem queue (proof : Bound) (link : Header.Linked library p)
    (inside : Inside m s q) (rep : Represents q n xs) (limit : n ≤ 1073741824) :
    QueueVC p m q := by
  have head : q.head < q.capacity := by rw [rep.capacity]; exact rep.head
  have cap : q.capacity ≤ 1073741824 := by rw [rep.capacity]; exact limit
  have pos : 1 ≤ q.capacity := Nat.zero_lt_of_lt head
  refine ⟨Library.Queue.Source.push_def link, Library.Queue.Source.pop_def link,?_,?_⟩
  · intro room
    exact ⟨tail proof inside rep limit (by rwa [rep.count,rep.capacity] at room),
      indexVC proof head (Nat.le_of_lt room) cap, (indexVC proof room pos cap).plus⟩
  · intro nonempty
    refine ⟨nextHead proof inside rep limit, indexVC proof head pos cap, ?_⟩
    rw [Int.natCast_sub nonempty]
    have := rep.count
    have := rep.bound
    exact arithmetic_int (by unfold Fits; omega)

end Theseus.Tests.PureSites

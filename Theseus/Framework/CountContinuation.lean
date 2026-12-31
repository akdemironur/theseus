import Theseus.Framework.CallObservation
import Theseus.Framework.MutableLaws

/-! Count one value across all cells of the returned slice. The caller
    loads the cells in one continuation, so every observation refers to
    the same execution and the same returned memory. -/
namespace Theseus.Framework.Buffer.Mutable.Concrete
open Logic Logic.Indexed

private def intInfo : Info := ⟨.int,.prvalue,""⟩
private def boolInfo : Info := ⟨.bool,.prvalue,""⟩

private def scanCode (needle : Int) : Addr → Nat → Code
  | _, 0 => []
  | a, n+1 =>
    .push (.loc a) :: .cast intInfo "LValueToRValue" :: .push (.num needle) ::
    .binary boolInfo "==" false :: .binary intInfo "+" false ::
    scanCode needle (advance a 1) n

/-- Discard the result, start at zero, and add the equality bit for
    each caller load. The last stack value becomes the normal outcome. -/
def countCode (a : Addr) (n : Nat) (needle : Int) : Code :=
  .drop :: .push (.num 0) :: scanCode needle a n

variable {p : Program} {m : Memory} {a : Addr} {ys : List Int} {g : Nat}

private theorem countOne {b : Block} {x : Int} (slot : Slot m a b g .int .live (.num x))
    (total : Nat) (needle : Int) (room : total < 2147483647) (k : Code) :
    To p (.live (.push (.loc a) :: .cast intInfo "LValueToRValue" :: .push (.num needle) ::
      .binary boolInfo "==" false :: .binary intInfo "+" false :: k) [.num total] m)
      (.live k [.num (↑(total + if x == needle then 1 else 0 : Nat))] m) := by
  let rest := Instr.push (.num needle) :: .binary boolInfo "==" false ::
    .binary intInfo "+" false :: k
  have load : castValue m intInfo.ty "LValueToRValue" (.loc a) = .ok (.num x) :=
    slot.load (by intro h; cases h)
  refine To.step (u := .live (.cast intInfo "LValueToRValue" :: rest)
    [.loc a,.num total] m) rfl rfl ?_
  refine To.step (u := .live rest [.num x,.num total] m) ?_ rfl ?_
  · change [applyCast intInfo "LValueToRValue" rest [.loc a,.num total] m] = _
    simp [applyCast,pop,load,Bind.bind,Except.bind]
    rfl
  refine To.step (u := .live (.binary boolInfo "==" false :: .binary intInfo "+" false :: k)
    [.num needle,.num x,.num total] m) rfl rfl ?_
  refine To.step (u := .live (.binary intInfo "+" false :: k)
    [boolean (x == needle),.num total] m) rfl rfl (Segment.one ?_ rfl)
  let bit : Nat := if x == needle then 1 else 0
  have eq : boolean (x == needle) = .num bit := by unfold boolean bit; split <;> rfl
  have fits : Fits (↑total + ↑bit) := by
    unfold Fits bit
    split <;> omega
  have add : binaryOp m intInfo.ty "+" (.num total) (.num bit) =
      .ok (m,.num (↑total + ↑bit)) := by
    change (arithmetic .int (↑total + ↑bit)).bind (fun v => Except.ok (m,v)) = _
    rw [arithmetic_int fits]
    rfl
  change [applyBinary intInfo "+" false k [boolean (x == needle),.num total] m] =
    [.live k [.num (↑(total + bit))] m]
  rw [eq,Int.natCast_add]
  simp [applyBinary,operands,add]

private theorem scan_steps (needle : Int) (total : Nat) (small : total + ys.length ≤ 2147483647)
    (cells : ∀ j, j < ys.length → ∃ b, Slot m (advance a j) b g .int .live (.num (Mutable.cell ys j))) :
    To p (.live (scanCode needle a ys.length) [.num total] m)
      (.final (.normal (↑(total + ys.count needle)))) := by
  induction ys generalizing a total with
  | nil =>
    simp only [scanCode,List.length_nil,List.count_nil,Nat.add_zero]
    exact Segment.one rfl rfl
  | cons x xs ih =>
    have head : ∃ b, Slot m a b g .int .live (.num x) := cells 0 (by simp)
    obtain ⟨_,slot⟩ := head
    have tail : ∀ j, j < xs.length → ∃ b,
        Slot m (advance (advance a 1) j) b g .int .live (.num (Mutable.cell xs j)) := by
      intro j hj
      rw [advance_add, Nat.add_comm]
      exact cells (j+1) (by simpa using hj)
    rw [List.length_cons] at small
    let bit : Nat := if x == needle then 1 else 0
    have rest := ih (total + bit) (by unfold bit; split <;> omega) tail
    rw [List.count_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact (countOne slot total needle (by omega) _).trans rest

theorem count_steps (v : Value) (needle : Int) (small : ys.length ≤ 2147483647)
    (cells : ∀ j, j < ys.length → ∃ b, Slot m (advance a j) b g .int .live (.num (Mutable.cell ys j))) :
    To p (.live (countCode a ys.length needle) [v] m)
      (.final (.normal (ys.count needle))) := by
  refine To.step (u := .live (.push (.num 0) :: scanCode needle a ys.length) [] m) rfl rfl ?_
  refine To.step (u := .live (scanCode needle a ys.length) [.num 0] m) rfl rfl ?_
  simpa using scan_steps (p := p) needle 0 (by simpa using small) cells

end Theseus.Framework.Buffer.Mutable.Concrete

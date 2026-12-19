import Theseus.Library.Ring.Model

/-! Model regressions for wrap, iteration, empty access and reuse.
The source-level witnesses are checked separately in Witness.lean. -/
namespace Theseus.Library.Ring.Model
open Circular

example :
    let q := Buffer.borrow [0] 1
    let full := push q 10
    let changed := push full 20
    full.step (.push 20) = (.pushed false,full) ∧
    changed.cells = [20] ∧ changed.count = 1 ∧ changed.head = 0 := by decide

example :
    let initial := Buffer.borrow [0,0,0] 3
    let q := [10,20,30,40].foldl push initial
    q.cells = [40,20,30] ∧ q.head = 1 ∧ order q = [some 20,some 30,some 40] ∧
    order (push q.advance.advance.advance 50) = [some 50] := by decide

example :
    let initial := Buffer.borrow [0,0,0,0] 4
    let q := [1,2,3,4,5,6].foldl push initial
    q.cells = [5,6,3,4] ∧ q.head = 2 ∧ order q = [some 3,some 4,some 5,some 6] := by decide

theorem no_empty_pop {n : Nat} {x : Int} {ys : List Int} :
    ¬ Law n [] (.pop x) ys := by intro h; cases h

theorem reuse :
    ∃ q, Trace Effect (Buffer.borrow [0] 1)
      [.push 10,.push 20,.iterate [20],.pop 20,.counts 0 1,.push 30,.front 30] q ∧
      Represents q 1 [30] := by
  apply trace (Represents.borrow rfl (by decide))
  exact .cons .push (.cons .push (.cons .iterate (.cons .pop
    (.cons .counts (.cons .push (.cons .front .nil))))))

end Theseus.Library.Ring.Model

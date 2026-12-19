import Theseus.Library.Dynamic.ClientCleanup

/-! Open dynamic reverse client. The header may be any implementation
satisfying the public reverse contract. -/
namespace Theseus.Library.Dynamic.Client
open Logic

theorem verify {p : Program} {d : Layout} {fn : String} {left xs right : List Int}
    {index : Nat} {answer : Int}
    (entry : Entry p d fn (left ++ xs ++ right) left.length xs.length index)
    (distinct : d.dataId ≠ d.answerId) (fits : ∀ z ∈ left ++ xs ++ right, Fits z)
    (bound : (left ++ xs ++ right).length ≤ 2147483647)
    (read : (left ++ xs.reverse ++ right)[index]? = some answer)
    (spec : Reverse.Spec p fn) : VerifiedMain p (· = answer) (fun _ => False) := by
  refine start (d := d) entry bound fits ?_
  intro γ
  refine invoke spec bound ?_
  intro out context room
  refine save context distinct room (by simpa using bound) read ?_
  exact dispose context distinct (finish context)

end Theseus.Library.Dynamic.Client

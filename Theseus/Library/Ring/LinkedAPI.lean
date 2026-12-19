import Theseus.Library.Ring.EndRule
import Theseus.Library.Ring.Links

/-! The same implementation proof and predicates supply both hand
clients. The empty-range control discharges neither endpoint's index
premise. -/
namespace Theseus.Library.Ring

theorem windowAPI : API window concrete attached iterator IteratorResult.lifetime :=
  api linkWindow

theorem weightedAPI : API weighted concrete attached iterator IteratorResult.lifetime :=
  api linkWeighted

theorem no_empty_loan (e : End) (x : Int) :
    ([] : List Int)[e.index 0]? ≠ some x := by simp

theorem endpoints_window :
    let xs : List Int := [20,30,40]
    xs[End.front.index xs.length]? = some 20 ∧ xs[End.back.index xs.length]? = some 40 ∧
    xs[End.back.index xs.length]? ≠ some 30 := by decide

end Theseus.Library.Ring

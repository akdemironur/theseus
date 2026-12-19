import Theseus.Library.RefArray.Elements
import Theseus.Library.RefArray.Implementation
import Theseus.Library.RefArray.Translation

/-! The same theorem discharges all four selected specializations.
No definition of a caller or precomputed outcome is needed. -/
namespace Theseus.Library.RefArray

variable {p : Program} {s : Site} {q : Mini.Plan}

theorem numbers_spec (link : Header.Linked library p) (small : Bool) :
    Spec p (if small then Selection.int2 else .int4).template concrete integers :=
  implementation (linked link _) integers (int_instances small)

theorem objects_spec (link : Header.Linked library p) (small : Bool) (q : Mini.Plan) :
    Spec p (if small then Selection.tracked2 else .tracked4).template concrete (objectsOf q) :=
  implementation (linked link _) (objectsOf q) (tracked_instances q small)

theorem reject_mixed_model (V : View Mini.Item) :
    ¬Spec p Selection.int2.template V (objectsOf q) := by
  intro bad
  have eq := congrArg TypeName.type bad.type
  cases eq

theorem reject_short (m : Memory) {x y : Number} :
    ¬Handles m Selection.int4.template s integers [x,y] := by
  intro bad
  have len : 2 = 4 := bad.length
  contradiction

theorem aliases (x : Mini.Item) :
    Transition s (objectsOf q) [x,x] .exchange .unit [x,x] :=
  .exchange (xs := [])

theorem reject_wrong_order {x y : Mini.Item} (different : x ≠ y) :
    ¬Transition s (objectsOf q) [x,y] .exchange .unit [x,y] := by
  intro bad
  have permute : ∀ {xs ys : List Mini.Item}, Transition s (objectsOf q) xs .exchange .unit ys →
      xs.getLast? = ys.head? := by
    rintro xs ys h
    cases h
    unfold ends
    rw [← List.cons_append,List.getLast?_append]
    rfl
  exact different (Option.some.inj (permute bad)).symm

end Theseus.Library.RefArray

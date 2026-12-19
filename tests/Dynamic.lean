import Theseus.Library.Dynamic.Bounds
import Theseus.Library.Dynamic.Delete

/-! Machine-level success and ownership boundary checks. Invalid deletes
below are evaluations of the model, never native inputs. -/
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Dynamic

private def m : Memory := ⟨#[none],[{}]⟩
private def i : Info := ⟨.ptr .int,.prvalue,"test"⟩
private def len (n : Int) := Expr.lit ⟨.int,.prvalue,"test"⟩ n
private def ai : Info := ⟨.array .int 2,.prvalue,"test"⟩
private def ai0 : Info := ⟨.array .int 0,.prvalue,"test"⟩
private def empty := install m (array 0 [])
private def arr := install m (array 5 [8,9])

private theorem scope : Scoped m := ⟨{},[],rfl,by decide⟩

example : Eval p (.newObj i (some (len 5)) (some (.initList ai [len 8,len 9]))) m
    (.ptr (addr m)) arr :=
  new_array rfl Eval.lit (t := 2) rfl
    (.cons (fun _ => Eval.lit) (.cons (fun _ => Eval.lit) .nil))
    (by decide) scope (by decide) (by decide) (by decide)

example : Allocated m arr true 5 (some [8,9,0,0,0]) :=
  array_allocated (xs := [8,9]) (by decide) (by decide) rfl

example : Eval p (.newObj i (some (len 0)) (some (.initList ai0 []))) m
    (.ptr (addr m)) empty :=
  new_array rfl Eval.lit (t := 0) rfl .nil (by decide) scope
    (by decide) (by decide) (by decide)

private theorem allocated : Allocated m empty true 0 (some []) :=
  array_allocated (xs := []) (by decide) (by decide) rfl

example : empty.load (.loc (addr m)) = .error (.ub "out-of-bounds access") :=
  allocated.end_pointer

example : To p (.live (.free i true :: k) (.ptr (addr m) :: vs) empty)
    (.live k (.unit :: vs) (released empty m.blocks.size)) := by
  obtain ⟨_,_,alloc,plain,_⟩ := allocated.storage
  exact Theseus.Library.Dynamic.free alloc plain (by simp)

example : (released empty m.blocks.size).blocks[m.blocks.size]? = some none := by
  obtain ⟨_,_,alloc,_⟩ := allocated.storage
  exact released_at alloc.present

example : arr.free false (.ptr (addr m)) = .error (.ub "mismatched or invalid delete") := rfl
example : arr.free true (.ptr ⟨1,2⟩) = .error (.ub "delete of interior pointer") := rfl
example : (released arr 1).free true (.ptr (addr m)) =
    .error (.ub "object outside its lifetime") := rfl

example : Eval p (.newObj i none (some (len 8))) m (.ptr (addr m)) (install m (scalar 8)) :=
  new_scalar rfl Eval.lit (by decide)

example : Eval p (.newObj i none none) m (.ptr (addr m)) (install m (uninit false 1)) :=
  new_scalar_uninit rfl (by decide)

example : To p (.live (.eval (.newObj i (some (len 0)) none) :: .drop :: k) vs m)
    (.live (.drop :: k) (.ptr (addr m) :: vs) (install m (uninit true 0))) :=
  new_uninit rfl (n := 0) Eval.lit (by decide) (by decide) (by intro a r h; cases h)

private def nullptr := Expr.cast i "NullToPointer" (len 0)

example (form : Bool) : Eval p (.deleteObj i form nullptr) m .unit m :=
  delete_null (Eval.cast Eval.lit (by decide) rfl)

-- A short runtime bound raises the length exception before the two
-- clauses, whereas the machine's finite array limit is an unsupported result.
example : To p
    (.live [.eval (.newObj i (some (len 1)) (some (.initList ai [len 8,len 9])))] [] m)
    (.live [.propagate (exception m)] [] (install m exceptionBlock)) :=
  invalid_throws (z := 1) Eval.lit (request := .scalars .int [len 8,len 9])
    rfl (by decide) rfl (by decide) (by intro h; cases h)

example (bound : Eval p e m (.num ↑(2^32 : Nat)) m) :
    To p (.live (.eval (.newObj i (some e) none) :: k) vs m)
      (checked i (.error (.unsupported "abstract allocation limit"))) :=
  Theseus.Library.Dynamic.cutoff rfl bound (.inl (Nat.le_refl _))

example : (staged m (building 5 2 (∅ : Std.TreeMap Nat Value))).leave.blocks[m.blocks.size]? =
    some none := rollback scope 2 ∅

example : To p (.live (.free i false :: k) (.ptr (addr m) :: vs) (install m (scalar 8)))
    (.live k (.unit :: vs) (released (install m (scalar 8)) m.blocks.size)) := by
  obtain ⟨_,_,alloc,plain,_⟩ := (scalar_allocated 8 (m := m) (by decide) rfl).storage
  exact Theseus.Library.Dynamic.free alloc plain (fun _ => rfl)

import Theseus.Library.Added
import Theseus.Library.Mini.TrackedCreator

namespace Theseus.Library.Mini.Tracked.Build


theorem add (f : Build) (W : Nat → Prop) : Added f.m f.allocated 5 W f.x.owns := by
  refine ⟨rfl,f.extent,?_,fun j lt _ => f.earlier j lt,?_⟩
  · intro j dead
    exact (f.earlier _ (Array.getElem?_eq_some_iff.mp dead).choose).trans dead
  · intro j lo hi outside
    simp only [Item.owns,x] at outside
    exact f.new_slots (by omega) hi

end Theseus.Library.Mini.Tracked.Build

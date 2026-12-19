import Theseus.Library.Queue.Constructor
import Theseus.Library.Queue.Destruction

/-! While leaving the queue, return the full borrowed allocation including
all cells before and after the borrowed subrange. -/

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Queue

example (f : Fresh) (n : Nat) (r : Range f.before f.base n) (p : Program)
    (k : Code) (vs : Stack) :
    ∃ out, To p (.live (.destroy "" (.loc f.site.loc) :: k) vs (f.after n))
        (.live k vs out) ∧
      out.blocks[f.base.block]? = f.before.blocks[f.base.block]? ∧
      out.blocks[f.site.root]? = some none ∧ out.blocks[f.site.root+4]? = some none ∧
      ¬ Layout out f.site := by
  have l := (Fresh.ready r []).layout
  obtain ⟨out,path,d⟩ := l.destroy (p := p) (k := k) (vs := vs)
  have lt := Fresh.before_bound r
  have outside : ¬ f.site.ownsBlock f.base.block := fun inside => Nat.not_le.mpr lt inside.1
  have dead := d.retired _ ⟨Nat.le_refl _,by omega⟩
  refine ⟨out,path,(d.same _ outside).trans ((f.constructed n).prior _ lt),
    dead,d.retired _ ⟨by omega,Nat.le_refl _⟩,?_⟩
  intro again
  have present := again.header
  simp [dead] at present

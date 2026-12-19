import Theseus.Framework.RangeMode
import Theseus.Library.Reverse.Contract
import Theseus.Library.Reverse.Invariant

namespace Theseus.Applications.Range
open Framework Framework.Buffer Library.Reverse Logic Logic.Indexed

structure Bounds where
  i : Nat
  n : Nat
  data : List Int

def sweep (xs : List Int) : Loop Bounds where
  valid s := Library.Reverse.Invariant xs s.data s.i s.n
  slots s := 3 + s.i
  locals s := [s.i,s.n]
  data s := s.data
  rank s := variant s.i s.n

def admissible (xs : List Int) := xs.length ≤ 2147483647

def Model (p : Program) (fn : String) := Contract p fn admissible cost List.reverse

theorem reference {p : Program} {fn : String} (proof : Model p fn) : Spec p fn := by
  intro γ m a g xs i arg len left right r ok room k vs
  refine Rule.consequence (proof γ m a g xs i arg len left right r ok room k vs) .rfl ?_
  intro e out word
  open Iris Iris.BI in
    exact sep_mono_left (pure_mono (fun ⟨h,l,f⟩ => ⟨h,l,⟨f.scopes,f.size,f.other,f.retired,f.buffer⟩⟩))

end Theseus.Applications.Range

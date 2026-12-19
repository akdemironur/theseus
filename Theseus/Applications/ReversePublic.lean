import Theseus.Framework.RangeClientMode
import Theseus.Library.Reverse.Contract

namespace Theseus.Applications.Range
open Framework Framework.Buffer Library.Reverse Logic Logic.Indexed

theorem fromSpec {p : Program} {fn : String} (proof : Spec p fn) :
    Contract p fn (fun xs => xs.length ≤ 2147483647) cost List.reverse := by
  intro γ m a g xs i arg len left right r ok room k vs
  refine Rule.consequence (proof γ m a g xs i arg len left right r ok room k vs) .rfl ?_
  intro e out word
  open Iris Iris.BI in
    exact sep_mono_left (pure_mono (fun ⟨h,l,f⟩ => ⟨h,l,⟨f.scopes,f.size,f.other,f.retired,f.buffer⟩⟩))

instance publicReverse {p : Program} {fn : String} :
    Caller.Interface (Spec p fn) p fn (fun xs => xs.length ≤ 2147483647) cost List.reverse :=
  ⟨fromSpec⟩

end Theseus.Applications.Range

import Theseus.Header
import Theseus.Library.Tutorial.Contract
import Theseus.Library.Tutorial.Library

/-! One implementation proof for every translation unit using the header. -/
namespace Theseus.Library.Tutorial
open Logic

theorem implementation {p : Program} (link : Header.Linked library p) : Spec p := by
  intro n input doubled
  refine RefSpec.prove (link.function rfl) (by decide) rfl ?_
  cpp_store
  · cpp_range
  cpp_return <;> first | rfl | exact doubled

end Theseus.Library.Tutorial

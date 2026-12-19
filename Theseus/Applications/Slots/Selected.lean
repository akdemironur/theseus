import Theseus.Framework.LabelMode
import Theseus.Applications.Slots.Body
import Theseus.Library.RefArray.Library

/-! Link the three observer methods to the actual selected definitions.
    The template spelling determines which class to look up. The field
    and parameter identities and expression labels come from the lookup. -/
namespace Theseus.Applications.Slots
open Library.RefArray Framework.Part

structure Binding where
  template : Template
  index : String
  offset : String

def read (c : Selection) : Query Binding := do
  let target := c.template
  let record ← Framework.layout library target.cls
  let field ← record.member 0
  let atArg ← formal (← Framework.definition library target.atFn).fn 1
  let slotArg ← formal (← Framework.definition library target.slotFn).fn 1
  return ⟨{ target with field := field.field.id },atArg.id,slotArg.id⟩

def bindingFor : Selection → Binding
  | .int2 => cpp_select% (read .int2)
  | .int4 => cpp_select% (read .int4)
  | .tracked2 => cpp_select% (read .tracked2)
  | .tracked4 => cpp_select% (read .tracked4)

def changes (b : Binding) : Framework.Sites.Pairing := do
  let d := b.template
  let refs := [Source.size d, Source.atRef d b.index, Source.slot d b.offset]
  let actual ← refs.mapM fun ref => do
    return (← Framework.definition library ref.name).fn.body
  Framework.Sites.compareSites (refs.map (·.body)) actual

def names (b : Binding) (diff : Framework.Sites.Table) : Names :=
  ⟨b.index,b.offset,fun k => (Framework.Sites.find diff k).getD k⟩

def args : Selection → Names
  | .int2 => names (bindingFor .int2) (cpp_sites% (changes (bindingFor .int2)))
  | .int4 => names (bindingFor .int4) (cpp_sites% (changes (bindingFor .int4)))
  | .tracked2 => names (bindingFor .tracked2) (cpp_sites% (changes (bindingFor .tracked2)))
  | .tracked4 => names (bindingFor .tracked4) (cpp_sites% (changes (bindingFor .tracked4)))

set_option maxRecDepth 8192 in
theorem selected (c : Selection) : Checked library (bindingFor c).template (args c) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · cases c <;> decide
  · cases c <;> decide
  · cases c <;> decide
  all_goals cases c <;> cpp_match_definition

theorem implementation {p : Program} (link : Header.Linked library p) (c : Selection) :
    Methods p (bindingFor c).template := by
  let h := selected c
  exact methods (n := args c) ⟨h.index,h.offset,h.capacity,link.record h.record,
    link.function h.size,link.function h.atRef,link.function h.slot⟩

end Theseus.Applications.Slots

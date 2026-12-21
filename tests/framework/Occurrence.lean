import Theseus.Framework.Occurrence
import Theseus.Framework.SelectionMode
import Theseus.Framework.WhileVC
import Theseus.Applications.Seek.Selected
import Theseus.Library.IntList.Library

namespace SourceSites
open Theseus Framework Framework.VC

-- Bind both positive examples directly to the same imported definitions as
-- the public traversals. The extra outer sequence in clear is significant.
namespace Scan
open Library.Search
abbrev D := Selection.int4.template
def method := cpp_select% (definition library (D.fn .object))
def site := cpp_select% (method.position 2)
def root : Occurrence := ⟨``Theseus.Library.Search.library, []⟩
def binding : Occurrence.At library (root.child 2) (D.fn .object) method.signature 17
    (.stmt site.statement) := ⟨method, rfl, rfl, rfl, rfl⟩

example (l : Header.Linked library p) :
    Occurrence.At p (root.child 2) (D.fn .object) method.signature 17 (.stmt site.statement) :=
  binding.link l

example : True := by
  fail_if_success
    have wrong : Occurrence.At library (root.child 1) (D.fn .object) method.signature 17
        (.stmt site.statement) := ⟨method, rfl, rfl, rfl, rfl⟩
  fail_if_success
    have wrong : Occurrence.At library (root.child 2) (D.fn .object) method.signature 16
        (.stmt site.statement) := ⟨method, rfl, rfl, rfl, rfl⟩
  trivial
end Scan

namespace Drain
open Library.IntList
def method := cpp_select% (definition library "_ZN7IntList5clearEv")
def site := cpp_select% (loopSite method 0)
def root : Occurrence := ⟨``Theseus.Library.IntList.library, []⟩
def binding : Occurrence.At library ((root.child 0).child 0) method.key method.signature 6
    (.stmt site.statement) := ⟨method, rfl, rfl, rfl, rfl⟩

example : True := by
  fail_if_success
    have wrong : Occurrence.At library (root.child 0) method.key method.signature 6
        (.stmt site.statement) := ⟨method, rfl, rfl, rfl, rfl⟩
  trivial
end Drain

example (o : Occurrence) : o.child 1 ≠ o.child 0 := by simp [Occurrence.child_inj]

#guard Occurrence.render ⟨.str .anonymous "a.b", [0, 1]⟩ ≠
  Occurrence.render ⟨`a.b, [0, 1]⟩
#guard Occurrence.render ⟨.str .anonymous "42", []⟩ ≠
  Occurrence.render ⟨.num .anonymous 42, []⟩

#print axioms Occurrence.child_inj
#print axioms Occurrence.Node.append
#print axioms Occurrence.At.unique
#print axioms Occurrence.At.below
#print axioms Occurrence.At.link
#print axioms Scan.binding
#print axioms Drain.binding
end SourceSites

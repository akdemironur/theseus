import Theseus.Framework
import NestedHeader

namespace checks
open Theseus Theseus.Logic

theorem nested {p : Program} (link : Header.Linked nestedheader p) (x : Int) (fit : Fits x) :
    cpp_ref p "adjust" [x ↦ if x < 1 then x+1 else x] returns (if x < 1 then x+1 else x) := by
  cpp_verify using link

example {p : Program} (_link : Header.Linked nestedheader p) : True := by
  fail_if_success
    have : cpp_ref p "adjust" [1 ↦ 2] returns 2 := by
      have fit : Fits 1 := by decide
      cpp_verify using _link <;> done
  trivial

end checks

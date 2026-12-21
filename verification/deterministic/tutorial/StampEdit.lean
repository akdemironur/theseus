import StampSpec
import StampModel
import RevisedHeader

namespace Stamp
open Theseus Framework

def edited := cpp_select% (definition revision "_Z5stampPii")

theorem reinstall {p : Program} (link : Header.Linked revision p) : API p := by
  constructor
  cpp_countdown (edited.link link) using (model 6)

end Stamp

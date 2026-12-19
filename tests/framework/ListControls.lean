import Theseus.Applications.ChainCallerRegister
import Theseus.Library.IntList.Interleaved

namespace checks
open Theseus Theseus.Library.IntList Theseus.Framework.Automatic

/--
error: unsolved goals
case «examples/library/list_interleaved.cpp:15:44»
V : View
lists : Spec interleaved V
⊢ 17 = 53
-/
#guard_msgs in
example {V : View} (lists : Spec interleaved V) : Complete interleaved 53 := by
  cpp_client
  change (17 : Int) = 53

open Theseus.Applications.Lists

example (V : View) (s : Site) (nodes : List Node) (id : String) (x : Int) :
    ¬ (table V).separate [.output id s.root x,.chain s nodes] := by
  intro bad
  have same := (List.pairwise_cons.mp bad).1 _ (.head _)
  exact same s.root (.head _) (.head _)

end checks

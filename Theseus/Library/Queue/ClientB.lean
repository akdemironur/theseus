import Theseus.Library.Queue.ClientStart

/-! Open caller for queue_b.cpp. -/
namespace Theseus.Library.Queue.ClientB
open Client

def source := file "examples/library/queue_b.cpp" false

def checks : List Test :=
  [⟨.push 10, true, 7, 31, 1⟩,
   ⟨.push 20, true, 8, 31, 2⟩,
   ⟨.pop none, true, 9, 31, 3⟩,
   ⟨.push 30, true, 10, 31, 4⟩,
   ⟨.pop none, true, 11, 31, 5⟩]

theorem caller {p : Program} {V : View}
    (entry : Entry p source 2 0 checks (.out 12)) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 20) (fun _ => False) :=
  verify spec entry ⟨by decide,by decide,by decide⟩
    (by decide) (by decide) (by unfold Logic.Fits; decide) (by decide) (by decide)

end Theseus.Library.Queue.ClientB

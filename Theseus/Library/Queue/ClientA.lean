import Theseus.Library.Queue.ClientStart

/-! Open caller for queue_a.cpp. -/
namespace Theseus.Library.Queue.ClientA
open Client

def source := file "examples/library/queue_a.cpp" true

def checks : List Test :=
  [⟨.pop (some 123), false, 7, 44, 1⟩,
   ⟨.push 10, true, 8, 31, 2⟩,
   ⟨.push 20, true, 9, 31, 3⟩,
   ⟨.push 30, true, 10, 31, 4⟩,
   ⟨.push 40, false, 11, 30, 5⟩,
   ⟨.pop (some 10), true, 12, 44, 6⟩,
   ⟨.push 40, true, 13, 31, 7⟩,
   ⟨.pop (some 20), true, 14, 44, 8⟩,
   ⟨.pop (some 30), true, 15, 44, 9⟩,
   ⟨.pop (some 40), true, 16, 44, 10⟩,
   ⟨.pop (some 40), false, 17, 43, 11⟩]

theorem caller {p : Program} {V : View}
    (entry : Entry p source 3 123 checks (.size 18)) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 0) (fun _ => False) :=
  verify spec entry ⟨by decide,by decide,by decide⟩
    (by decide) (by decide) (by unfold Logic.Fits; decide) (by decide) (by decide)

end Theseus.Library.Queue.ClientA

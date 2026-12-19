import Theseus.Library.Mini.HistoryExchange
import Theseus.Library.Mini.HistoryLink
import Theseus.Library.Mini.Links
import Theseus.Library.Mini.AssignRules
import Theseus.Library.Mini.Sharing

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini

-- The same linked program discharges both the transfer and the
-- independent-vector framing obligations used in history composition.
example : History.Spec program concrete concretePlan Tracked.Members ∧
    Shared concrete concretePlan ∧ Transfer.Assignment program concrete concretePlan :=
  ⟨History.implementation linked,sharing,Transfer.assignment linked⟩

-- Reuse is admissible for a moved-from object under every budget.
example {s : Site} {m : Memory} {r : Plan} {b : Budget} {i j pos arg : String}
    (live : Layout m s (.empty r)) (name : m.lookup s.id = .ok (.loc s.loc)) :
    History.Admits program concrete concretePlan Tracked.Members s m (.empty r) b
      ([⟨i,pos,.reserve true 4 arg⟩,⟨j,pos,.capacity⟩].map (History.Line.call s.id))
      [.reserve true 4,.capacity] :=
  History.script (xs := [⟨i,pos,.reserve true 4 arg⟩,⟨j,pos,.capacity⟩])
    (v := concrete) live name (by
      intro l mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · change Fits (4 : Int)
        unfold Fits; decide
      · trivial)

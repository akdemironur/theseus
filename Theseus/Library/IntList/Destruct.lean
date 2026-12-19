import Theseus.Library.IntList.Destructor

/-! After clear returns, the live null head can end its lifetime.
Exactly the receiver, head and all previously reachable node blocks
expire, along with the nested calls' private slots. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {s : Site} {xs : List Node} {k : Code} {vs : Stack}

namespace Destructor

theorem finish (h : Ready m s xs) :
    To p (.live (.destroyMembers (.loc s.loc) :: .barrier :: k) vs (after m s xs))
      (.live k vs (out m s xs)) := by
  have empty := (ready h).drain
  have stored : Ready (after m s xs) s [] .destroying :=
    empty.transport (fun _ own => Object.holes_at (empty.layout.owned own) _) empty.runtime
  exact (OneField.teardown (s := single s) (t := ptrTy) (v := .ptr .null)
    (Nat.lt_succ_self _) stored.header stored.field.present rfl).trans barrier

end Destructor

theorem destroy (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live k vs out) [.entered ⟨s.loc,0,dtorName⟩] ∧ Destroyed s xs m out ∧ Guarded out :=
  ⟨_,(Destructor.run link h g space).trans (Destructor.finish h),Destructor.effects h g⟩

end Theseus.Library.IntList

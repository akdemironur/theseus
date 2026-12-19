import Theseus.Library.Mini.PlanContract
import Theseus.Library.Mini.PlanOwnership

namespace Theseus.Library.Mini

noncomputable def concretePlan : PlanView where
  live r m := PlanLayout m r
  own := budget
  runtime l := l.direct.runtime
  address l := l.direct.address
  extend l keep rt := l.transport (fun j h lt => keep j lt h) rt

open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem concretePlan.exclusive {γ : GName} {r : Plan} {b c : Budget} :
    concretePlan.own γ r b ∗ concretePlan.own γ r c ⊢ False := by
  change tickets γ (planBatch r b) ∗ tickets γ (planBatch r c) ⊢ False
  iintro ⟨A,B⟩
  ihave %disjoint := tickets.disjoint $$ [$A $B]
  exact False.elim (disjoint (ownerKey r.root) (List.mem_cons_self ..) (List.mem_cons_self ..))

end Theseus.Library.Mini

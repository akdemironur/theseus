import Theseus.Library.Mini.Contract
import Theseus.Library.Mini.PlanContract

/-! Several vectors can refer to the same plan without sharing a table
or element block. A change to that plan preserves any disjoint vector
whose own footprint is unchanged and whose plan remains live. -/
namespace Theseus.Library.Mini

structure Shared (v : View) (pv : PlanView) : Prop where
  disjoint : ∀ {s q m}, v.live s q m → ∀ j, q.owns s j → ¬q.plan.owns j
  restore : ∀ {s q m out}, v.live s q m → pv.live q.plan out →
    (∀ j, j < m.blocks.size → q.owns s j → out.blocks[j]? = m.blocks[j]?) → v.live s q out

end Theseus.Library.Mini

import Theseus.Library.Mini.GrowthAPI
import Theseus.Library.Mini.Shared

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

variable {v : Mini.View} {pv : PlanView} {p : Program} {s : Site} {q : Mini.State}
  {g : Growth} {i : Info} {ref bound : Expr} {b : Budget} {k : Code} {vs : Stack}
  {w : Word} {Φ : Post} {γ : GName} {j : Nat} {x : Item}
  (spec : Growth.Constructor p v pv) (live : v.live s q g.f.before)
  (plan : pv.live g.r g.f.before) (shared : q.plan = g.r) (borrow : q.Borrow j x)
  (room : g.f.bs.size+9 ≤ 2^31) (type : i.ty = ty)
  (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
  (count : Eval p bound g.f.destination (.num g.cap) g.f.destination)
  (ordinary : Object.Ordinary k)

include spec live plan shared borrow room type reference count ordinary

-- The old vector stays readable across construction of a separate
-- temporary, even though both refer to the same charged plan.
example (frame : Shared v pv) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (pos : 0 < g.cap) (le : g.cap ≤ limit)
    (next : ∀ out, g.Created out → v.live g.f.site g.state out → Projection out x →
      heap γ out ∗ usingPlan v pv γ g.f.site g.state (b.spend .allocation) ∗ v.own γ s q ⊢
        wp p (.live k vs out) w Φ) :
    heap γ g.f.before ∗ pv.own γ g.r b ∗ v.own γ s q ⊢
      wp p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before) w Φ := by
  refine spec.normal plan room type reference count ordinary legal ok pos le w Φ _ ?_
  intro e out word
  unfold Growth.successPost
  iintro ⟨H,⟨%facts,T⟩,V⟩
  obtain ⟨rfl,rfl,built,fresh,valid⟩ := facts
  have old := frame.restore live (shared.symm ▸ valid)
    (fun j lt hit => built.other j lt (shared ▸ frame.disjoint live _ hit))
  ihave %access := v.inspect old borrow $$ [$H $V]
  simp only [resume,List.append_nil]
  iapply next out built fresh access $$ [$H $T $V]

-- Failure returns the original budget and each old block unchanged.
-- The integer exception is still owned by the continuation.
example {rest : Code} (zero : b.allocations = 0) (safe : escapesCleanup g.ex k = false)
    (empty : g.f.sc = {}) (unwind : nextUnwind g.ex k = .cleanup [.leave] rest)
    (next : ∀ out, Projection out x → (∀ j, g.f.bs.size ≤ j → j < g.table →
        out.blocks[j]? = some none) →
      heap γ out ∗ (pv.own γ q.plan b ∗ Catch.rights γ g.table 71) ∗ v.own γ s q ⊢
        wp p (.live (.propagate g.ex :: rest) vs out) w Φ) :
    heap γ g.f.before ∗ pv.own γ g.r b ∗ v.own γ s q ⊢
      wp p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before) w Φ := by
  refine spec.refused plan room type reference count ordinary zero safe empty unwind w Φ _ ?_
  intro e out word
  unfold Growth.failurePost
  iintro ⟨H,⟨%facts,T⟩,V⟩
  obtain ⟨rfl,rfl,_,valid,kept,holes⟩ := facts
  have old := v.extend live (out := out) (fun j lt _ => kept j lt) (pv.runtime valid)
  ihave %access := v.inspect old borrow $$ [$H $V]
  simp only [resume,List.append_nil]
  rw [shared] at next
  iapply next out access holes $$ [$H $T $V]

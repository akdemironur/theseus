import Theseus.Library.Mini.PopStep

/-! A deletion changes the final item and its plan. Resetting the vacated
pointer slot completes the new prefix and preserves every earlier item. -/
namespace Theseus.Library.Mini.Pop
open Logic Logic.Indexed

def deleting (q : State) (x : Item) (j : Nat) := x.owns j ∨ q.plan.owns j
def during (s : Site) (q : State) (x : Item) (j : Nat) :=
  s.count.block = j ∨ deleting q x j

variable {m out : Memory} {s : Site} {q : State} {x y : Item} {b : Budget}
  {phase : Phase} {t : Block} {j : Nat}

theorem step (last : ItemAt m q.plan x) (plan : PlanAt m q.plan b)
    (scopes : out.scopes = m.scopes) (size : out.blocks.size = m.blocks.size+1)
    (retired : out.blocks[m.blocks.size]? = some none)
    (freed : ∀ j, x.owns j → out.blocks[j]? = some none)
    (other : ∀ j, j < m.blocks.size → ¬x.owns j → ¬q.plan.owns j → out.blocks[j]? = m.blocks[j]?) :
    Reclaim m out 1 (deleting q x) x.owns := by
  have rt : out.constantFloor = none := by
    simpa only [Memory.constantFloor,scopes] using plan.layout.direct.runtime
  refine ⟨scopes,rt,size,?_,?_,freed,?_⟩
  · intro j lo hi
    rw [show j = m.blocks.size by omega,retired]
  · intro j dead
    exact (other j (Array.getElem?_eq_some_iff.mp dead).choose
      (fun hit => (last.occupied hit).live dead) (fun hit => (plan.layout.occupied hit).live dead)).trans dead
  · exact fun j lt no => other j lt (fun hit => no (.inl hit)) (fun hit => no (.inr hit))

theorem after (h : Ready m s (q.push x) phase)
    (deleted : Reclaim (lower m s q x) out 1 (deleting q x) x.owns) :
    Reclaim m out 1 (during s q x) x.owns := by
  have narrow : Reclaim m (lower m s q x) 0 (during s q x) (fun _ => False) :=
    (effect h).mono (fun _ eq => .inl eq) (fun _ a => a)
  exact (narrow.trans (deleted.mono (F := x.owns) (fun _ v => .inr v) (fun _ a => a))).mono
    (fun _ a => a) (fun _ a => .inr a)

theorem touched (q : State) {j : Nat} (hit : during s q x j) : (q.push x).touches s j := by
  rcases hit with rfl|item|plan
  · exact .inl (.inl s.ownsCount)
  · exact .inl (.inr (Ready.item_owns q item))
  · exact .inr plan

theorem kept (h : Ready m s (q.push x) phase) (mem : y ∈ q.items) (owned : y.owns j) :
    ¬during s q x j ∧ q.table ≠ j := by
  have inside : Mini.inside q.items j := ⟨y,mem,owned⟩
  have dyn : (q.push x).dynamic j := .inr (State.inside_push.mpr (.inl inside))
  refine ⟨?_,fun eq => h.layout.legal.before.distinct (eq.symm ▸ inside)⟩
  rintro (rfl|last|plan)
  · exact h.layout.distinct _ s.ownsCount dyn
  · exact h.layout.legal.fresh last inside
  · exact h.layout.external _ (.inr dyn) plan

theorem retained (h : Ready m s (q.push x) phase)
    (deleted : Reclaim (lower m s q x) out 1 (deleting q x) x.owns)
    (tab : LiveTable (lower m s q x) q.table t (q.items ++ [x]) q.cap) :
    VectorAt out s q phase ∧ LiveTable out q.table t (q.items ++ [x]) q.cap := by
  refine ⟨(vector h.vector).transport ?_ deleted.runtime,tab.positive,tab.legal,tab.space,
    tab.table.transport (deleted.same _ (Array.getElem?_eq_some_iff.mp tab.table.allocated.present).choose
      ?_) deleted.runtime⟩
  · intro j own lt
    exact deleted.same j lt (fun change => change.elim
      (fun last => h.layout.distinct j own (Ready.item_owns q last))
      (h.layout.external j (.inl own)))
  · rintro (item|plan)
    · exact h.tab_noitem item rfl
    · exact h.tab_noplan plan

theorem completed (h : Ready m s (q.push x) phase)
    (v : VectorAt out s q phase) (tab : LiveTable out q.table t (q.items ++ [x]) q.cap)
    (plan : PlanAt out q.plan b) (change : Reclaim m out 1 (during s q x) x.owns) :
    let result := reset out q t
    Reclaim m result 1 ((q.push x).touches s) x.owns ∧
      Ready result s q phase ∧ PlanAt result q.plan b := by
  have atIndex := slots_live (xs := q.items ++ [x]) (i := q.size) (x := x) (by simp [State.size]) q.cap
  have cell := tab.table.slot _ _ atIndex
  have rt : (reset out q t).constantFloor = none := change.runtime
  have broad := change.mono (V := (q.push x).touches s) (F := x.owns)
    (fun _ hit => touched q hit) (fun _ a => a)
  have same (j : Nat) (ne : q.table ≠ j) : (reset out q t).blocks[j]? = out.blocks[j]? := by
    simp [reset,put,ne]
  have plan' : PlanAt (reset out q t) q.plan b :=
    plan.transport (fun _ own _ => same _ (fun eq => h.tab_noplan (eq.symm ▸ own))) rt
  refine ⟨broad.then_write cell (.ptr .null) (.inl (.inr h.tab_owns)),?_,plan'⟩
  refine h.reduce (v.transport (fun j own _ => same j (Ne.symm (h.tab_ne own))) rt)
    plan'.layout (.live tab.pop) ?_
  intro y mem
  apply (h.items y (List.mem_append_left _ mem)).transport _ rt
  intro j own lt
  obtain ⟨kept,ne⟩ := kept h mem own
  exact (same j ne).trans (change.same _ lt kept)

end Theseus.Library.Mini.Pop

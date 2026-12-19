import Theseus.Library.Mini.Context
import Theseus.Library.Mini.RemoveSyntax
import Theseus.Logic.Compound

/-! The vector is transiently shorter before delete. Its old last
slot still contains the pointer and the element is still live. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q : State} {x : Item} {b : Budget} {j : Nat}
  {phase : Phase} {p : Program} {t : Block}

theorem Ready.positive (h : Ready m s (q.push x) phase) : 0 < q.cap := by
  have le := h.layout.legal.space
  rw [State.push_size] at le
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) le

theorem Ready.fullTable (h : Ready m s (q.push x) phase) :
    ∃ t, LiveTable m q.table t (q.items ++ [x]) q.cap := by
  have table := h.table
  have get : ∀ {j xs cap}, Backing m j xs cap → 0 < cap → ∃ t, LiveTable m j t xs cap := by
    intro j xs cap actual pos
    cases actual with
    | zero => omega
    | live tab => exact ⟨_,tab⟩
  exact get table h.positive

theorem Ready.tab_owns (h : Ready m s (q.push x) phase) : (q.push x).dynamic q.table :=
  .inl ⟨Nat.ne_of_gt h.positive,rfl⟩

theorem Ready.item_owns (q : State) (mem : x.owns j) : (q.push x).dynamic j :=
  .inr (State.inside_push.mpr (.inr mem))

theorem Ready.last (h : Ready m s (q.push x) phase) : ItemAt m q.plan x :=
  h.items x (by simp [State.push])

theorem Ready.tab_ne (h : Ready m s (q.push x) phase) (own : s.owns j) : j ≠ q.table :=
  fun eq => h.layout.distinct j own (eq.symm ▸ h.tab_owns)

theorem Ready.tab_noitem (h : Ready m s (q.push x) phase) (mem : x.owns j) : j ≠ q.table :=
  fun eq => h.layout.legal.distinct (State.inside_push.mpr (.inr (eq ▸ mem)))

theorem Ready.tab_noplan (h : Ready m s (q.push x) phase) : ¬ q.plan.owns q.table :=
  h.layout.external _ (.inr h.tab_owns)

theorem Ready.last_noplan (h : Ready m s (q.push x) phase) (j : Nat) (mem : x.owns j) :
    ¬ q.plan.owns j := h.layout.external _ (.inr (Ready.item_owns q mem))

theorem Site.ownsCount (s : Site) : s.owns s.count.block := by simp [Site.owns,Site.count]

namespace Pop

def lower (m : Memory) (s : Site) (q : State) (x : Item) :=
  put m s.count (OneField.member s.root 16 .int (.num (q.push x).size)) (.num q.size)

theorem effect (h : Ready m s (q.push x) phase) :
    Reclaim m (lower m s q x) 0 (fun j => s.count.block = j) (fun _ => False) :=
  Reclaim.write h.vector.count _ rfl

theorem before (h : Ready m s (q.push x) phase) (ctx : Context m s (q.push x)) :
    Exec p Source.decrement m (lower m s q x) := by
  have eq : ((q.push x).size : Int) - 1 = q.size := by rw [State.push_size]; simp
  have fits : Fits (((q.push x).size : Int) - 1) := by
    have lo := h.layout.legal.before.space
    have hi := h.layout.legal.limit
    change q.cap ≤ limit at hi
    unfold Fits
    unfold limit at hi
    omega
  have one : Eval p (.lit (Source.info "149:10") 1) m (.num 1) m := Eval.lit
  have sub := eval_subtract (i := Source.info "149:5" .int .lvalue) rfl one
    ((ctx.inside h.vector).count "149:5") h.vector.count fits
  rw [eq] at sub
  exact Exec.discard sub

theorem vector (v : VectorAt m s (q.push x) phase) :
    VectorAt (lower m s q x) s q phase := by
  have rt := v.count.runtime
  have root := v.layout.direct.transport (out := lower m s q x)
    (by simp [lower,put,Site.loc,Site.count]) rt
  have plan := v.plan.transport (out := lower m s q x)
    (by simp [lower,put,Site.plan,Site.count]) rt
  have data := v.data.transport (out := lower m s q x)
    (by simp [lower,put,Site.data,Site.count]) rt
  have count := v.count.after (w := .num q.size) trivial
  have capacity := v.capacity.transport (out := lower m s q x)
    (by simp [lower,put,Site.capacity,Site.count]) rt
  exact ⟨⟨root,⟨_,plan.present⟩,⟨_,data.present⟩,⟨_,count.present⟩,⟨_,capacity.present⟩⟩,
    plan,data,count,capacity⟩

theorem lowered (h : Ready m s (q.push x) phase) (ctx : Context m s (q.push x))
    (tab : LiveTable m q.table t (q.items ++ [x]) q.cap) (plan : PlanAt m q.plan b) :
    let mid := lower m s q x
    Context mid s (q.push x) ∧ ItemAt mid q.plan x ∧ PlanAt mid q.plan b ∧
    LiveTable mid q.table t (q.items ++ [x]) q.cap := by
  have change := effect h
  have wide : Reclaim m (lower m s q x) 0 ((q.push x).touches s) (fun _ => False) :=
    change.mono (by rintro j rfl; exact .inl (.inl s.ownsCount)) (fun _ a => a)
  refine ⟨ctx.keep wide (fun _ a => a),
    h.last.transport ?_ h.runtime,plan.transport ?_ h.runtime,tab.positive,tab.legal,tab.space,
    tab.table.transport (change.same _ (h.present (.inl (.inr h.tab_owns)))
      (h.tab_ne s.ownsCount)) h.runtime⟩
  · intro j own lt
    exact change.same j lt (fun eq => h.layout.distinct j (eq ▸ s.ownsCount) (Ready.item_owns q own))
  · intro j own lt
    exact change.same j lt (fun eq => h.layout.external j (.inl (eq ▸ s.ownsCount)) own)

theorem pointer (v : VectorAt m s q phase) (ctx : Context m s (q.push x))
    (tab : LiveTable m q.table t (q.items ++ [x]) q.cap) :
    Eval p Source.lastPointer m (.ptr x.loc) m :=
  tab.table.read ((ctx.inside v).loadData _) ((ctx.inside v).loadCount _)
    (slots_live (by simp [State.size]) _)

def reset (m : Memory) (q : State) (t : Block) := put m ⟨q.table,q.size⟩ t (.ptr .null)

theorem unbind (v : VectorAt m s q phase) (ctx : Context m s (q.push x))
    (tab : LiveTable m q.table t (q.items ++ [x]) q.cap) :
    Exec p Source.resetLast m (reset m q t) := by
  have atIndex := slots_live (xs := q.items ++ [x]) (x := x) (i := q.size)
    (by simp [State.size]) q.cap
  have lhs := tab.table.at_index (p := p) (ia := Source.info "151:5" ptrTy .lvalue)
    ((ctx.inside v).loadData "151:5") ((ctx.inside v).loadCount "151:10") atIndex
  exact Exec.discard (eval_assign (Eval.cast Eval.lit (by decide) rfl)
    lhs (tab.table.slot _ _ atIndex))

end Pop
end Theseus.Library.Mini

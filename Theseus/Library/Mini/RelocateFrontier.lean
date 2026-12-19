import Theseus.Library.Mini.RelocateItem
import Theseus.Library.Mini.GrowthPublish

/-! The base memory is the live method frame, before entering the body
block. At the head of the first loop all surviving new blocks belong
to the temporary. The old vector is still intact. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

def temp (m : Memory) (q : State) (n : Nat) : Growth :=
  ⟨⟨m.blocks,"d30",{},m.scopes⟩,q.plan,n⟩
def site (m : Memory) : Site := ⟨"d30",m.blocks.size⟩
def strip (m mid : Memory) : Memory := ⟨mid.blocks,m.scopes⟩

structure Base (m : Memory) (s : Site) (q : State) (b : Budget) : Prop where
  ready : Ready m s q
  plan : PlanAt m q.plan b
  legal : b.Legal
  context : Context m s q

structure Frontier (m mid : Memory) (s : Site) (q u : State) (n : Nat) (b : Budget) : Prop where
  base : Base m s q b
  scope : mid.scopes = (temp m q n).f.scheduled :: m.scopes
  effect : Added m (strip m mid) (9+6*u.size) q.plan.owns (u.owns (site m))
  fresh : ∀ j, u.owns (site m) j → m.blocks.size ≤ j
  tmp : Ready mid (site m) u
  plan : PlanAt mid q.plan (pay b (u.size+1))
  legal : (pay b (u.size+1)).Legal
  paid : Enough b u.size
  shared : u.plan = q.plan
  space : q.size ≤ n
  cap : u.cap = n
  bound : u.size ≤ q.size
  contents : u.contents = List.replicate u.size 0

variable {m mid out : Memory} {s : Site} {q u : State} {n j : Nat} {b : Budget}

theorem pay_zero (b : Budget) : pay b 0 = b := by simp [pay]

theorem pay_next (ok : Enough b n) :
    (pay b n).spend .allocation = pay b (n+1) := by
  unfold pay Budget.spend
  simp only [Budget.left,Budget.replace]
  split
  · rename_i neg
    simp [show ¬0 < b.allocations by omega]
  · rename_i pos
    have lt : 0 < b.allocations - n := by unfold Enough at ok;omega
    simp [Int.sub_sub];omega

theorem pay_first (ok : b.allocations ≠ 0) : b.spend .allocation = pay b 1 := by
  simpa only [pay_zero] using pay_next (n := 0) (b := b) (by unfold Enough;omega)

theorem next_iff (ok : Enough b n) :
    (pay b (n+1)).allocations ≠ 0 ↔ Enough b (n+1) := by
  unfold Enough at *
  unfold pay
  split <;> simp <;> omega

theorem seed_of (h : Base m s q b) (ok : b.allocations ≠ 0) (pos : 0 < n)
    (space : q.size ≤ n) (c : (temp m q n).Created mid)
    (tmp : Ready mid (site m) (temp m q n).state) (paid : PlanAt mid q.plan (pay b 1)) :
    Frontier m mid s q (temp m q n).state n b := by
  let g := temp m q n
  refine ⟨h,c.scopes,⟨rfl,?_,?_,c.other,?_⟩,?_,tmp,paid,?_,?_,rfl,space,rfl,Nat.zero_le _,rfl⟩
  · change mid.blocks.size = m.blocks.size + (9+6*0)
    simpa only [Nat.mul_zero,Nat.add_zero] using (show mid.blocks.size = m.blocks.size+9 from c.size)
  · intro j dead
    have no : ¬q.plan.owns j := fun hit => (h.ready.occupied (.inr hit)).live dead
    exact (c.other j (Array.getElem?_eq_some_iff.mp dead).choose no).trans dead
  · intro j lo hi free
    change j < mid.blocks.size at hi
    rw [c.size] at hi
    have outside : ¬(site m).owns j := fun hit => free (.inl hit)
    have ne : g.table ≠ j := fun eq => free (.inr (.inl ⟨Nat.ne_of_gt pos,eq⟩))
    change m.blocks.size+8 ≠ j at ne
    change j < m.blocks.size+9 at hi
    change ¬(m.blocks.size ≤ j ∧ j ≤ m.blocks.size+4) at outside
    exact c.retired j (show m.blocks.size+5 ≤ j by omega) (show j < m.blocks.size+8 by omega)
  · rintro j (obj|⟨_,rfl⟩|⟨_,mem,_⟩)
    · exact obj.1
    · exact Nat.le_add_right _ _
    · cases mem
  · change (pay b 1).Legal
    rw [← pay_first ok]
    exact h.legal.spend _
  · change Enough b 0
    unfold Enough;omega

theorem seed (h : Base m s q b) (ok : b.allocations ≠ 0) (pos : 0 < n)
    (le : n ≤ limit) (space : q.size ≤ n) :
    let g := temp m q n
    Frontier m (g.result b) s q g.state n b := by
  intro g
  have plan : PlanAt g.f.before g.r b := h.plan.enter
  have c := Growth.created plan
  have tmp := Growth.result_ready plan pos le
  have paid := Growth.result_plan plan
  rw [show g.r = q.plan from rfl,pay_first ok] at paid
  exact seed_of h ok pos space c tmp paid

namespace Frontier

theorem size (a : Frontier m mid s q u n b) :
    mid.blocks.size = m.blocks.size + (9+6*u.size) := a.effect.size

theorem apart (a : Frontier m mid s q u n b) (r : Nat) (hit : q.owns s r) :
    ¬u.owns (site m) r :=
  fun own => Nat.not_lt_of_ge (a.fresh r own) (a.base.ready.present (.inl hit))

theorem earlier (a : Frontier m mid s q u n b) (lt : j < m.blocks.size)
    (free : ¬q.plan.owns j) : mid.blocks[j]? = m.blocks[j]? := a.effect.same j lt free

theorem old (a : Frontier m mid s q u n b) : Ready mid s q :=
  a.base.ready.replan a.plan.layout (fun _ own lt =>
    a.earlier lt (a.base.ready.layout.external _ own))

theorem pair (a : Frontier m mid s q u n b) :
    Pair mid s q (site m) u (pay b (u.size+1)) := by
  refine ⟨a.old,a.tmp,a.plan,a.legal,a.shared,a.cap.symm ▸ a.space,a.apart,?_,?_⟩
  · simp only [Memory.lookup,a.scope]
    rfl
  obtain ⟨r,look,nz,free,atSelf⟩ := a.base.context.bound
  refine ⟨r,?_,nz,free,(a.earlier (Array.getElem?_eq_some_iff.mp atSelf).choose
    (fun pl => free (.inr pl))).trans atSelf⟩
  simp only [Memory.lookup,a.scope]
  exact look

end Frontier
end Theseus.Library.Mini.Relocate

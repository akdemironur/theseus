import Theseus.Library.Ring.WeightedTraversal

/-! A named cursor is promoted from the initializer into the for
scope. At loop exit its complete object, fields and every intervening
allocation are retired. Only earlier cell values may have changed. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Weighted
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def cursor (m : Memory) := IteratorResult.named m.blocks {} m.scopes "d21"
def installed (m mid : Memory) := (cursor m).Installed {} "d21" m.scopes mid

variable {p : Program} {V : View} {I : IteratorView} {L : IteratorLifetime I}
  {m mid out final : Memory} {cost : Nat} {W : Nat → Prop} {γ : GName}
  {k : Code} {hist : Logic.Word} {Φ : Post} {R : Assertion} {parent : Addr} {j : Nat}

theorem outside (i : Nat) (lt : i < m.blocks.size) : ¬ (cursor m).owns i :=
  fun own => (Nat.not_lt_of_le (IteratorResult.fresh own)) lt

theorem closed (made : installed m mid) (step : Changes mid out cost W)
    (gone : (cursor m).Destroyed out final) :
    Changes m (restoreScope m final) (7+cost) (fun _ => True) := by
  obtain ⟨_,size,old,new⟩ := made
  change mid.blocks.size = m.blocks.size+7 at size
  refine ⟨rfl,?_,?_,?_,?_,by simp⟩
  · change final.blocks.size = _
    rw [gone.size,step.size,size,Nat.add_assoc]
  · intro i ge lt
    change final.blocks[i]? = some none
    by_cases here : (cursor m).owns i
    · exact gone.retired i here
    rw [gone.same i here]
    rcases Nat.lt_or_ge i mid.blocks.size with early|late
    · exact step.dead i (new i ge early here)
    exact step.retired i late (gone.size ▸ lt)
  · intro i hi
    have lt := (Array.getElem?_eq_some_iff.mp hi).choose
    exact (gone.same i (outside i lt)).trans (step.dead i ((old i lt).trans hi))
  · intro i b hb
    have lt := (Array.getElem?_eq_some_iff.mp hb).choose
    obtain ⟨cells,eq⟩ := step.shape i b ((old i lt).trans hb)
    exact ⟨cells,(gone.same i (outside i lt)).trans eq⟩

theorem expire (made : installed m mid) (step : Changes mid out cost W)
    (gone : (cursor m).Destroyed out final) :
    final.leave = restoreScope m final := by
  have scope := gone.scopes.trans (step.scopes.trans made.1)
  have dead := gone.retired (cursor m).root (.inl rfl)
  simp only [Memory.leave,scope,IteratorResult.binding,List.foldl_cons,List.foldl_nil,dead,Memory.expire]
  have same : Memory.retire final.blocks.size final.blocks (cursor m).root = final.blocks := by
    cases final.blocks.size with
    | zero => rfl
    | succ _ => rw [Memory.retire,dead]
  rw [same]
  rfl

theorem exit {vs : Stack} (api : Iterators p V I L) (rt : m.constantFloor = none)
    (made : installed m mid) (tracked : L.held (cursor m) mid) (step : Changes mid out cost W)
    (next : ∀ after, Changes m after (7+cost) (fun _ => True) →
      iprop(heap γ after ∗ R ⊢ wp p (.live k vs after) hist Φ)) :
    heap γ out ∗ (I.own (cursor m).site γ parent j ∗ (cursor m).storage γ) ∗ R ⊢
      wp p (.live (.leave :: k) vs out) hist Φ := by
  let promoted : IteratorResult := ⟨m.blocks,m.scopes,.named "d21"⟩
  have listing : out.scopes = promoted.scheduled :: promoted.rest :=
    step.scopes.trans made.1
  have runtime : out.constantFloor = none := by
    rw [Memory.constantFloor,listing]
    exact rt
  have held := L.changed tracked step
  have active := L.active held
  apply To.wp (IteratorResult.leave listing active)
  refine api.retire (cursor m) γ out parent j (.expire :: k) vs held runtime hist Φ R ?_
  intro e final ev
  iintro ⟨H,%facts,R⟩
  obtain ⟨rfl,rfl,gone⟩ := facts
  have expired : To p (.live (.expire :: k) vs final) (.live k vs (restoreScope m final)) := by
    rw [← expire made step gone]
    exact Segment.one rfl rfl
  have transfer : heap γ final ⊢ heap γ (restoreScope m final) :=
    heap.transport (fun _ _ h => h) rt
  ihave H := transfer $$ H
  simp only [resume,List.append_nil]
  iapply expired.wp (next _ (closed made step gone)) $$ [$H $R]

end Theseus.Library.Ring.Client.Weighted

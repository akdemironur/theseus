import Theseus.Library.IntList.Contract

/-! Dynamic inventory is exact at method boundaries, independently of
the list's caller frame. A change in an output cell cannot introduce
an allocation. The only fresh dynamic storage is the new push node. -/
namespace Theseus.Library.IntList

variable {m out : Memory} {s : Site} {xs ys : List Node} {action : Action}
  {j : Nat} {arr : Bool}

theorem Effect.existing (e : Effect m out s xs action) (lt : j < m.blocks.size) :
    DynamicAt out j arr ↔ DynamicAt m j arr ∧ ¬action.reclaimed xs j := by
  constructor
  · rintro ⟨b,live,kind⟩
    have keep : ¬action.reclaimed xs j := by
      intro removed
      rw [e.freed _ removed] at live
      cases live
    refine ⟨?_,keep⟩
    have old := Array.getElem?_eq_getElem lt
    cases eq : m.blocks[j] with
    | none =>
      rw [e.dead j (old.trans (congrArg some eq))] at live
      cases live
    | some a =>
      have present := old.trans (congrArg some eq)
      obtain ⟨cells,updated⟩ := e.shape j a present keep
      cases Option.some.inj (Option.some.inj (live.symm.trans updated))
      exact ⟨a,present,kind⟩
  · rintro ⟨⟨b,old,kind⟩,keep⟩
    obtain ⟨cells,updated⟩ := e.shape j b old keep
    exact ⟨_,updated,kind⟩

theorem Effect.fresh (V : View) (e : Effect m out s xs action)
    (after : V.live out s (action.next m xs)) (ge : m.blocks.size ≤ j) :
    DynamicAt out j arr ↔ arr = false ∧ ∃ n ∈ action.next m xs, n.root = j := by
  by_cases own : inside (action.next m xs) j
  · exact V.dynamic after (.inr own)
  constructor
  · rintro ⟨b,live,_⟩
    rw [e.retired j ge (Array.getElem?_eq_some_iff.mp live).choose own] at live
    cases live
  · rintro ⟨_,n,mem,rfl⟩
    exact (own ⟨n,mem,by simp [Node.owns]⟩).elim

theorem Effect.no_orphans (V : View) (e : Effect m out s xs action)
    (_before : V.live m s xs) (after : V.live out s (action.next m xs)) :
    (DynamicAt out j arr ∧ ¬footprint s (action.next m xs) j) ↔
      (DynamicAt m j arr ∧ ¬footprint s xs j) := by
  have classify : footprint s xs j → action.reclaimed xs j ∨ footprint s (action.next m xs) j := by
    rintro (site|node)
    · exact .inr (.inl site)
    cases action with
    | empty => exact .inr (.inr node)
    | push => exact .inr (.inr (inside_cons.mpr (.inr node)))
    | pop =>
      cases xs with
      | nil => exact (inside_nil node).elim
      | cons _ _ => exact (inside_cons.mp node).imp_right Or.inr
    | reverse => exact .inr (.inr (inside_reverse.mpr node))
    | clear => exact .inl node
  constructor
  · rintro ⟨dyn,away⟩
    have lt : j < m.blocks.size := by
      apply Nat.lt_of_not_ge
      intro ge
      obtain ⟨_,n,mem,rfl⟩ := (Effect.fresh V e after ge).mp dyn
      exact away (.inr ⟨n,mem,by simp [Node.owns]⟩)
    obtain ⟨old,keep⟩ := (e.existing lt).mp dyn
    exact ⟨old,fun own => (classify own).elim keep away⟩
  · rintro ⟨dyn,away⟩
    have lt : j < m.blocks.size := by
      obtain ⟨_,live,_⟩ := dyn
      exact (Array.getElem?_eq_some_iff.mp live).choose
    have keep : ¬action.reclaimed xs j := by
      intro remv
      apply away
      right
      cases action <;> cases xs <;> simp only [Action.reclaimed] at remv <;>
        first | contradiction | exact remv | exact inside_cons.mpr (.inl remv)
    refine ⟨(e.existing lt).mpr ⟨dyn,keep⟩,?_⟩
    rintro (site|node)
    · exact away (.inl site)
    exact (Action.source node).elim (fun old => away (.inr old)) (Nat.not_le_of_lt lt)

inductive History (V : View) (s : Site) :
    Memory → List Node → List Action → Memory → List Node → Prop
  | nil {m : Memory} {xs : List Node} : V.live m s xs → History V s m xs [] m xs
  | step {m out : Memory} {xs ys : List Node} {a : Action} : V.live m s xs → a.valid s xs → m.blocks.size + a.cost xs ≤ 2^31 →
      Effect m mid s xs a → History V s mid (a.next m xs) rest out ys →
      History V s m xs (a :: rest) out ys

namespace History
variable {V : View} {actions : List Action}

theorem first (h : History V s m xs actions out ys) : V.live m s xs := by
  cases h <;> assumption

theorem refinement (h : History V s m xs actions out ys) :
    values ys = actions.foldl (fun zs a => a.update zs) (values xs) := by
  induction h with
  | nil => rfl
  | step _ _ _ _ _ ih => simpa only [List.foldl_cons,Action.refinement] using ih

def budget (xs : List Int) : List Action → Nat
  | [] => 0
  | a :: rest =>
    let here := match a with
      | .empty => 1
      | .push _ => 8
      | .pop .. => if xs.isEmpty then 1 else 2
      | .reverse => xs.length + 2
      | .clear => xs.length + 1
    here + budget (a.update xs) rest

theorem size (h : History V s m xs actions out ys) :
    out.blocks.size = m.blocks.size + budget (values xs) actions := by
  induction h with
  | nil => rfl
  | @step _ _ _ _ _ _ a _ _ _ e _ ih =>
    rw [ih,e.size,Action.refinement,Nat.add_assoc]
    cases a <;> simp [budget,values,Action.cost]

theorem no_orphans (h : History V s m xs actions out ys) :
    (DynamicAt out j arr ∧ ¬footprint s ys j) ↔ (DynamicAt m j arr ∧ ¬footprint s xs j) := by
  induction h with
  | nil => rfl
  | step before _ _ change tail ih => exact ih.trans (Effect.no_orphans V change before tail.first)

theorem teardown {final : Memory} (h : History V s m xs actions out ys)
    (finish : Destroyed s ys out final) :
    DynamicAt final j arr ↔ DynamicAt m j arr ∧ ¬footprint s xs j := by
  rw [← h.no_orphans]
  constructor
  · rintro ⟨b,live,kind⟩
    have lt : j < out.blocks.size := by
      apply Nat.lt_of_not_ge
      intro ge
      rw [finish.retired _ ge (Array.getElem?_eq_some_iff.mp live).choose] at live
      cases live
    have away : ¬footprint s ys j := by
      intro own
      rw [finish.expired _ own] at live
      cases live
    exact ⟨⟨b,(finish.other _ lt away).symm.trans live,kind⟩,away⟩
  · rintro ⟨⟨b,live,kind⟩,away⟩
    exact ⟨b,(finish.other _ (Array.getElem?_eq_some_iff.mp live).choose away).trans live,kind⟩

end History
end Theseus.Library.IntList

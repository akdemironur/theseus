import Theseus.Library.Concurrent.History

/-! A well-formed prefix contains zero, one, two or three events for each
identifier. Filtering retains the order of the intervening machine steps. -/
namespace Theseus.Library.Concurrent.History

variable {h : Log} {i j : Id} {o : Op} {a : Answer} {e : Event}

def project (h : Log) (i : Id) := h.filter (fun e => decide (e.id = i))

theorem project_end : project (h ++ [e]) i =
    if e.id = i then project h i ++ [e] else project h i := by
  by_cases same : e.id = i <;> simp [project,same]

theorem project_mem (eq : e.id = i) : e ∈ project h i ↔ e ∈ h := by
  simp [project,eq]

def Cursor.index : Cursor → Nat
  | .idle k | .called k _ | .committed k _ _ => k

def Shape (i : Id) (es : Log) (c : Cursor) : Prop :=
  if i.seq < c.index then
    ∃ op ans, es = [.call i op,.commit i ans,.ret i ans]
  else if c.index < i.seq then es = []
  else match c with
    | .idle _ => es = []
    | .called _ op => es = [.call i op]
    | .committed _ op ans => es = [.call i op,.commit i ans]

theorem Protocol.shape (valid : Protocol h) (i : Id) :
    Shape i (project h i) (cursor h i.tid) := by
  induction valid with
  | empty => simp [cursor,Shape,Cursor.index,project]
  | @call h j op old idle ih =>
    rw [project_end]
    by_cases t : j.tid = i.tid
    · rw [← t] at ih ⊢
      rw [idle] at ih
      rw [cursor_call]
      by_cases eq : j = i
      · subst j
        simp [Shape,Cursor.index,Event.id] at ih ⊢
        exact ih
      · have ne : i.seq ≠ j.seq := fun x => eq (by cases i; cases j; simp_all)
        rcases Nat.lt_or_gt_of_ne ne with ord | ord <;>
          simp [Shape,Cursor.index,Event.id,eq,ord] at ih ⊢ <;> exact ih
    · rw [cursor_other (show (Event.call j op).id.tid ≠ i.tid from t),
          ite_eq_right (show (Event.call j op).id ≠ i from fun eq => t (congrArg Id.tid eq))]
      exact ih
  | @commit h j op ans old called ih =>
    rw [project_end]
    by_cases t : j.tid = i.tid
    · rw [← t] at ih ⊢
      rw [called] at ih
      rw [cursor_commit called]
      by_cases eq : j = i
      · subst j
        simp [Shape,Cursor.index,Event.id] at ih ⊢
        rw [ih]; rfl
      · have ne : i.seq ≠ j.seq := fun x => eq (by cases i; cases j; simp_all)
        rcases Nat.lt_or_gt_of_ne ne with ord | ord <;>
          simp [Shape,Cursor.index,Event.id,eq,ord] at ih ⊢ <;> exact ih
    · rw [cursor_other (show (Event.commit j ans).id.tid ≠ i.tid from t),
          ite_eq_right (show (Event.commit j ans).id ≠ i from fun eq => t (congrArg Id.tid eq))]
      exact ih
  | @ret h j op ans old committed ih =>
    rw [project_end]
    by_cases t : j.tid = i.tid
    · rw [← t] at ih ⊢
      rw [committed] at ih
      rw [cursor_ret]
      by_cases eq : j = i
      · subst j
        simp [Shape,Cursor.index,Event.id] at ih ⊢
        exact ⟨op,ans,by rw [ih]; rfl⟩
      · have ne : i.seq ≠ j.seq := fun x => eq (by cases i; cases j; simp_all)
        rcases Nat.lt_or_gt_of_ne ne with lt | gt
        · simp [Shape,Cursor.index,Event.id,eq,lt,Nat.lt_succ_of_lt lt] at ih ⊢
          exact ih
        · simp [Shape,Cursor.index,Event.id,eq,gt,show ¬i.seq < j.seq by omega,
              show ¬i.seq < j.seq + 1 by omega] at ih ⊢
          exact ih
    · rw [cursor_other (show (Event.ret j ans).id.tid ≠ i.tid from t),
          ite_eq_right (show (Event.ret j ans).id ≠ i from fun eq => t (congrArg Id.tid eq))]
      exact ih

/-- The order of two distinct occurrences, possibly with intervening events. -/
def Before {α : Type} (l : List α) (x y : α) : Prop := [x,y].Sublist l

theorem before_end {α : Type} {l : List α} {x y z : α} :
    Before (l ++ [z]) x y ↔ Before l x y ∨ y = z ∧ x ∈ l := by
  have eq : [x,y] = [y,x].reverse := rfl
  unfold Before
  rw [eq,← List.sublist_reverse_iff,← List.sublist_reverse_iff]
  simp [List.sublist_cons_iff,and_assoc]

theorem Before.left {α : Type} {l : List α} {x y : α} (h : Before l x y) : x ∈ l :=
  List.Sublist.subset h (by simp)

theorem Before.right {α : Type} {l : List α} {x y : α} (h : Before l x y) : y ∈ l :=
  List.Sublist.subset h (by simp)

theorem Protocol.idle (p : Protocol h) (wait : cursor h i.tid = .idle i.seq) :
    project h i = [] := by
  simpa [Shape,Cursor.index,wait] using p.shape i

theorem Protocol.called (p : Protocol h) (wait : cursor h i.tid = .called i.seq o) :
    project h i = [.call i o] := by
  simpa [Shape,Cursor.index,wait] using p.shape i

theorem Protocol.committed (p : Protocol h) (wait : cursor h i.tid = .committed i.seq o a) :
    project h i = [.call i o,.commit i a] := by
  simpa [Shape,Cursor.index,wait] using p.shape i

theorem Protocol.completed (p : Protocol h) (ret : Event.ret i a ∈ h) :
    ∃ op, project h i = [.call i op,.commit i a,.ret i a] := by
  have seen : Event.ret i a ∈ project h i := (project_mem rfl).mpr ret
  have s := p.shape i
  unfold Shape at s
  split at s
  · obtain ⟨op,ans,eq⟩ := s
    simp [eq] at seen
    exact ⟨op,by rw [eq,seen]⟩
  · split at s
    · simp [s] at seen
    · split at s <;> simp [s] at seen

theorem Protocol.past (p : Protocol h) (prior : Event.call i o ∈ h) (tid : j.tid = i.tid)
    (ready : cursor h j.tid = .idle j.seq) :
    i.seq < j.seq ∧ ∃ answer, Event.ret i answer ∈ h := by
  have seen : Event.call i o ∈ project h i := (project_mem rfl).mpr prior
  have s := p.shape i
  rw [← tid,ready] at s
  by_cases earlier : i.seq < j.seq
  · simp [Shape,Cursor.index,earlier] at s
    obtain ⟨_,ans,eq⟩ := s
    refine ⟨earlier,ans,(project_mem (h:=h) (i:=i) (e:=.ret i ans) rfl).mp ?_⟩
    simp [eq]
  · simp [Shape,Cursor.index,earlier] at s
    by_cases next : j.seq < i.seq <;> simp [next] at s <;> simp [s] at seen

/-- A thread cannot start another call before returning from the previous
one. This also excludes repeated identifiers. -/
theorem Protocol.thread (p : Protocol h) {op : Op} (same : i.tid = j.tid)
    (edge : Before h (.call i o) (.call j op)) :
    i.seq < j.seq ∧ ∃ answer, Before h (.ret i answer) (.call j op) := by
  induction p with
  | empty => have bad := edge.left; contradiction
  | @call h k operation prior ready ih =>
    rcases before_end.mp edge with old | ⟨eq,mem⟩
    · obtain ⟨lt,r,earlier⟩ := ih old
      exact ⟨lt,r,before_end.mpr (.inl earlier)⟩
    · cases eq
      obtain ⟨lt,r,returned⟩ := prior.past mem same.symm ready
      exact ⟨lt,r,before_end.mpr (.inr ⟨rfl,returned⟩)⟩
  | commit _ _ ih | ret _ _ ih =>
    rcases before_end.mp edge with old | ⟨eq,_⟩
    · obtain ⟨lt,r,earlier⟩ := ih old
      exact ⟨lt,r,before_end.mpr (.inl earlier)⟩
    · contradiction

theorem Protocol.point (p : Protocol h) (hit : Event.commit i a ∈ h) :
    ∃ op, project h i = [.call i op,.commit i a] ∨
      project h i = [.call i op,.commit i a,.ret i a] := by
  have seen : Event.commit i a ∈ project h i := (project_mem rfl).mpr hit
  have s := p.shape i
  unfold Shape at s
  split at s
  · obtain ⟨op,ans,eq⟩ := s
    simp [eq] at seen
    exact ⟨op,.inr (by rw [eq,seen])⟩
  · split at s
    · simp [s] at seen
    · split at s <;> simp [s] at seen
      exact ⟨_,.inl (by rw [s,seen])⟩

theorem Protocol.interval (p : Protocol h) (ret : Event.ret i a ∈ h) :
    ∃ op, List.Sublist [.call i op,.commit i a,.ret i a] h := by
  obtain ⟨op,eq⟩ := p.completed ret
  refine ⟨op,?_⟩
  rw [← eq]
  exact List.filter_sublist

theorem Protocol.unique (p : Protocol h) {op : Op}
    (call : Event.call i o ∈ h) (other : Event.call i op ∈ h) : o = op := by
  replace call : Event.call i o ∈ project h i := (project_mem rfl).mpr call
  replace other : Event.call i op ∈ project h i := (project_mem rfl).mpr other
  have s := p.shape i
  unfold Shape at s
  split at s
  · obtain ⟨_,_,eq⟩ := s
    simp [eq] at call other
    exact call.trans other.symm
  · split at s
    · simp [s] at call
    · split at s <;> simp [s] at call other <;> exact call.trans other.symm

end Theseus.Library.Concurrent.History

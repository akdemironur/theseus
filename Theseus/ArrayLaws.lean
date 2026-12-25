import Theseus.ArrayDeclaration
import Theseus.MemoryLaws

namespace Theseus

/-- Read the full instruction sequence directly from the indexed source
    clauses. The suffix begins at the first index outside that prefix. -/
theorem ScalarItems.ordered (h : ScalarItems i a t n xs k code) :
    code = (xs.zipIdx n).flatMap (fun (x, j) =>
        [Instr.eval x, .storeItem x.info {a with index := j}]) ++
      .fillTail i a (n + xs.length) t :: k := by
  induction h with
  | done => rfl
  | next _ ih =>
    rw [ih, List.zipIdx_cons, List.flatMap_cons, List.length_cons,
      ← Nat.add_assoc, Nat.add_right_comm _ 1]
    rfl

private theorem startChildren_scopes {t : Ty}
    (child : ∀ {m out : Memory} {a : Addr}, m.beginArray a t = .ok out → out.scopes = m.scopes)
    {m out : Memory} {xs : List Addr}
    (h : xs.foldlM (fun mem a => mem.beginArray a t) m = .ok out) : out.scopes = m.scopes := by
  induction xs generalizing m with
  | nil => cases h; rfl
  | cons a xs ih =>
    rw [List.foldlM_cons] at h
    cases he : m.beginArray a t <;> simp only [he, Bind.bind, Except.bind] at h
    · contradiction
    · exact (ih h).trans (child he)

/-- Marking all scalar rows as pending cannot alter the current binding
    or ownership, even if the row tree already exists. -/
theorem Memory.beginArray_scopes {m out : Memory} {a : Addr} {t : Ty}
    (h : m.beginArray a t = .ok out) : out.scopes = m.scopes := by
  induction t generalizing m out a with
  | array t n ih =>
    rw [Memory.beginArray] at h
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h; rfl
    · split at h
      · contradiction
      · split at h <;> try contradiction
        rw [← Array.foldlM_toList] at h
        have same := startChildren_scopes (t := t) (fun hh => ih hh) h
        exact same
  | _ => cases h

theorem scalarReservation_lookup {m out : Memory}
    (h : scalarReservation m x = .ok (out, a)) : out.lookup x.id = .ok (.loc a) := by
  unfold scalarReservation at h
  split at h
  · exact Memory.reserveLocalArray_lookup h
  · contradiction

theorem aggregateReservation_lookup {m out : Memory}
    (h : aggregateReservation p m x t n = .ok (out, a)) : out.lookup x.id = .ok (.loc a) := by
  unfold aggregateReservation at h
  rcases hr : m.reserveArray t n false p.records with f | ⟨reserved, v⟩ <;>
    simp only [hr, Bind.bind, Except.bind] at h
  · contradiction
  cases v <;> try contradiction
  rename_i addr
  cases hb : reserved.bind x.id true (.loc addr) <;> simp only [hb] at h
  · contradiction
  cases h
  exact (Memory.reference_alias hb).1

/-- Before any element runs, a successful declaration has already
    installed the lexical name for its array. -/
private theorem ArrayPreparation.bound
    (h : ArrayPreparation p x loc t n k vs m e result)
    (live : result = .live code stack out) :
    ∃ a, out.lookup x.id = .ok (.loc a) := by
  cases h with
  | scalar fit hr items =>
    cases live
    exact ⟨_, scalarReservation_lookup hr⟩
  | aggregate fit hr route =>
    have bound := aggregateReservation_lookup hr
    cases route with
    | records | vacuous =>
      cases live
      exact ⟨_, bound⟩
    | rows ht supplied hb =>
      cases live
      exact ⟨_, by simp only [Memory.lookup, Memory.beginArray_scopes hb]; exact bound⟩
    | @failure _ _ f => cases f <;> contradiction
    | missing => contradiction
  | @scalarError f | @aggregateError f =>
    cases f <;> contradiction
  | excess | invalid => contradiction

theorem ArrayDeclaration.bound (h : ArrayDeclaration p x e k vs m result)
    (live : result = .live code stack out) :
    ∃ a, out.lookup x.id = .ok (.loc a) := by
  cases h with
  | direct _ plan | cleanup plan =>
    cases plan with
    | ready _ _ _ _ prepared => exact prepared.bound live
    | mismatch | invalid => contradiction

end Theseus

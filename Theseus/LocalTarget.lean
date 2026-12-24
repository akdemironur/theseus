import Theseus.ObjectStorage

namespace Theseus.Memory

def localOwner? (m : Memory) (name : String) : Option String := do
  let .ok (.loc a) := m.lookup name | none
  let some b ← m.blocks[a.block]? | none
  let owner ← b.localDecl
  let .ok (.loc p) := m.lookup owner | none
  if p = a then some owner else none

theorem localTarget_iff {name owner : String} :
    LocalTarget m name owner ↔ m.localOwner? name = some owner := by
  constructor
  · rintro ⟨hx, hb, ho, hp⟩
    simp [localOwner?, hx, hb, ho, hp]
  · intro h
    unfold localOwner? at h
    split at h <;> try contradiction
    rename_i a hx
    rcases hb : m.blocks[a.block]? with _ | (_ | b) <;> simp [hb] at h
    cases ho : b.localDecl with
    | none => simp [ho] at h
    | some id =>
      simp [ho] at h
      split at h <;> try contradiction
      rename_i p hp
      split at h <;> try contradiction
      rename_i eq
      cases h
      exact .named hx hb ho (eq ▸ hp)

theorem localOwner_alias {m : Memory} {name alias : String}
    (same : m.lookup name = m.lookup alias) :
    m.localOwner? name = m.localOwner? alias := by
  simp only [localOwner?, same]

end Theseus.Memory

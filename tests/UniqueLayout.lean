import Theseus.Library.Unique.Layout
import Theseus.Library.Unique.Syntax

open Theseus Theseus.Library.Unique

example {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == assignName) = some Source.assign := Source.assign_def link

-- The distinguished null address cannot designate owned storage.
example (m : Memory) : ¬ Target m (some 0) := by
  rintro ⟨_,a,_⟩
  exact a.nz rfl

example {m : Memory} {s : Site} (h : Layout m s) :
    ¬ Target m (some s.root) ∧ ¬ Target m (some s.member) :=
  ⟨fun t => h.outside t (.inl rfl),fun t => h.outside t (.inr rfl)⟩

-- Updating the physical field to null need not release the old pointee.
example {m : Memory} {s : Site} {q : Point} (h : Ready m s q) :
    Ready (Logic.Indexed.put m s.field (s.image q) (ptr none)) s none :=
  h.write trivial

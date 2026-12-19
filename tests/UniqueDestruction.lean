import Theseus.Library.Unique.Destruction

open Theseus Theseus.Logic Theseus.Library.Unique

variable {p : Program} {s : Site} {m : Memory} {k : Code} {vs : Stack} {j : Nat}

-- Destruction on the normal and exceptional paths has the same suffix
-- rule. Exactly one entry is attributed to this generation of the root.
example (link : Header.Linked library p) (h : Ready m s (some j))
    (room : m.blocks.size + 1 ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live k vs out) [.entered ⟨s.loc,0,dtorName⟩] ∧
      out.blocks[s.root]? = some none ∧ out.blocks[s.member]? = some none ∧
      out.blocks[j]? = some none ∧ ¬ Ready out s (some j) := by
  obtain ⟨out,path,post⟩ := destroy (vs := vs) (k := k) link h room
  have gone := post.expired s.root (.inl (.inl rfl))
  refine ⟨out,path,gone,post.expired _ (.inl (.inr rfl)),post.expired j (.inr rfl),?_⟩
  intro old
  have invalid := old.layout.header
  rw [gone] at invalid
  cases invalid

-- An owner emptied earlier must leave the transferred allocation intact.
example {out : Memory} (post : Destroyed s none m out) (live : Ready m s none)
    (released : Target m (some j)) : Target out (some j) := by
  refine released.transport ?_
  intro i eq lt
  cases eq
  exact post.other j lt (fun h =>
    h.elim (live.layout.outside released) (fun impossible => by cases impossible))

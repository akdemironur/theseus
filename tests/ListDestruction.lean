import Theseus.Library.IntList.Destruct

open Theseus Theseus.Logic Theseus.Library.IntList

variable {p : Program} {m : Memory} {s : Site} {xs : List Node} {k : Code} {vs : Stack}

-- The actual destructor consumes none of a second list's representation,
-- including when the first list is already empty.
example {t : Site} {ys : List Node} (link : Header.Linked library p)
    (h : Ready m s xs) (other : Ready m t ys) (g : Guarded m)
    (disjoint : ∀ j, footprint t ys j → ¬ footprint s xs j)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live k vs out) [.entered ⟨s.loc,0,dtorName⟩] ∧ Ready out t ys ∧
      ∀ a, reaches m (top xs) a → out.blocks[a.block]? = some none := by
  obtain ⟨out,path,post,_⟩ := destroy (k := k) (vs := vs) link h g space
  refine ⟨out,path,other.transport (fun j own =>
    post.other j (other.layout.owned own) (disjoint _ own)) post.runtime,?_⟩
  intro a reach
  exact ((post.reclaimed_iff h a.block).mpr (.inr ⟨a,reach,Nat.le_refl _,by omega⟩)).2

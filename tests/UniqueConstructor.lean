import Theseus.Library.Unique.MoveConstructor

open Theseus Theseus.Logic Theseus.Library.Unique

variable {p : Program} {m : Memory} {f : Fresh} {d : Site} {q : Point}
  {k : Code} {vs : Stack} {i : Info}

-- The default declaration starts before local reservation and schedules
-- just this destructor. Its member is allocated directly after the root.
example (link : Header.Linked library p) (runtime : f.before.constantFloor = none)
    (nz : f.bs.size ≠ 0) (type : i.ty = ty) (room : f.bs.size + 3 ≤ 2^31) :
    ∃ out, To p (.live (.exec (f.stmt i emptyName []) :: k) vs f.before) (.live k vs out) ∧
      out.scopes = f.scheduled :: f.rest ∧ out.blocks.size = f.bs.size + 3 ∧
      Ready out ⟨f.id,f.bs.size,f.bs.size+1⟩ none := by
  have avail : f.destination.blocks.size + 2 ≤ 2^31 := by simpa [Fresh.destination] using room
  obtain ⟨out,path,post,ready⟩ := empty (k := k) (vs := vs) link (f.pending nz runtime) type avail
  refine ⟨out,(Fresh.begin_empty (by omega)).trans path,post.scopes,?_,?_⟩
  · simpa [Fresh.destination] using post.size
  · simpa [Fresh.site,Fresh.destination] using ready

-- A move keeps the transferred target and empties the source even when
-- that source was empty on entry. A subsequent get must see null.
example (link : Header.Linked library p) (h : Pending f m) (type : i.ty = ty)
    (src : Ready m d q) (prior : d.member < f.bs.size) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 5 ≤ 2^31) (call : Info) :
    ∃ out, To p (.live (f.tail i moveName k) (.loc d.loc :: vs) m) (.live k vs out) ∧
      Ready out (f.site m) q ∧
      To p (.live (.invoke call getName [0] :: k) (.ptr d.loc :: vs) out)
        (.live k (ptr none :: vs) (Theseus.Library.Method.padded out 1)) := by
  obtain ⟨out,path,post,dst,cleared⟩ := move (vs := vs) link h type src prior ordinary (by omega)
  exact ⟨out,path,dst,Theseus.Library.Unique.get link cleared rfl (ordinary _ _)
    (by rw [post.size]; omega)⟩

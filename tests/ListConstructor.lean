import Theseus.Library.IntList.Construct

open Theseus Theseus.Logic Theseus.Library.IntList
variable {p : Program} {f : Fresh} {i : Info} {vs : Stack} {k : Code}

-- An empty() call on the newly initialized head must return true.
example (link : Header.Linked library p) (runtime : f.before.constantFloor = none)
    (g : Guarded f.before) (type : i.ty = ty) (space : f.bs.size + 4 ≤ 2^31)
    (ordinary : Object.Ordinary k) (call : Info) :
    ∃ out, To p (.live (.exec (f.stmt i) :: k) vs f.before) (.live k vs out) ∧
      out.scopes = f.scheduled :: f.rest ∧
      To p (.live (.invoke call emptyName [0] :: k) (.ptr f.site.loc :: vs) out)
        (.live k (boolean true :: vs) (Theseus.Library.Method.padded out 1)) := by
  obtain ⟨out,path,post,guard,ready⟩ :=
    construct (vs := vs) (k := k) link runtime g type (by omega)
  exact ⟨out,path,post.scopes,empty link ready guard rfl (ordinary _ _)
    (by rw [post.size]; omega)⟩

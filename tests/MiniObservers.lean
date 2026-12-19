import Theseus.Library.Mini.Observers
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Library.Mini

example : Observers program concrete := observers linked

-- Method-level at() returns the element's identity and consumes exactly
-- two private call slots. It cannot read beyond the live prefix.
example {s : Site} {q : Library.Mini.State} {m : Memory} {i : Nat} {x : Item}
    (h : Ready m s q) (borrow : q.Borrow i x) (site : Info) (order : List Nat) (stack vs : Stack)
    (k : Code) (hd : gather order stack = ([.ptr s.loc,.num i],vs))
    (safe : Object.Ordinary k) (space : m.blocks.size + 2 ≤ 2^31) :
    To program (.live (.invoke site atName order :: k) stack m)
      (.live k (.loc x.loc :: vs) (Library.Method.padded m 2)) :=
  access linked h borrow site order stack vs k hd safe space

example {s : Site} {q : Library.Mini.State} {m : Memory} (h : Ready m s q)
    {i : Nat} (lo : q.size ≤ i) (hi : i < q.cap) :
    (slots q.items q.cap)[i]? = some .null :=
  Decidable.byContradiction (fun ne => Nat.not_lt_of_ge lo ((h.prefix hi).mp ne))

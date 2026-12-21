import tests.framework.pure.SaturateSites

namespace Theseus.Tests.Islands.Directed
open Library.Circular

theorem advance : Advance := by
  intro n _ h i
  unfold slot
  rw [Nat.mod_add_mod,Nat.add_assoc,Nat.add_comm 1]

theorem progress : Reverse.Progress := by
  intro node todo done
  rw [List.reverse_cons,List.append_assoc]
  rfl

open Library.Queue Library.Circular

theorem pop {p : Program} {m : Memory} {s : Site} {q : Buffer Int} {n : Nat}
    {x : Int} {xs : List Int} (link : Header.Linked library p) (inside : Inside m s q)
    (rep : Represents q n (x::xs)) (limit : n ≤ 1073741824) : Pop.VC p m q n xs :=
  Pop.checked advance link inside rep limit

open Library.IntList

theorem reverse {p : Program} {m : Memory} {s : Library.IntList.Site} {node : Node}
    {todo done all : List Node} {holes : Nat} (link : Header.Linked Library.IntList.library p)
    (turn : Turn m s (node::todo) done) (space : m.blocks.size + 2 + holes < 2^31)
    (order : (node::todo).reverse ++ done = all.reverse) :
    Reverse.VC p m s node todo done all holes :=
  Reverse.checked progress link turn space order

end Theseus.Tests.Islands.Directed

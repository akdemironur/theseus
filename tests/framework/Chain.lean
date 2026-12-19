import Theseus.Applications.ChainPublic
import Theseus.Library.IntList.Clear

/- Only the comparison imports the previous bodies. -/
namespace Theseus
open Library Library.IntList Applications Applications.Nodes

example : type_of% (@IntList.clear) := @clearPath
example : type_of% (@IntList.empty) := by
  intro p m s xs i order args vs k
  exact @emptyPath m s xs p i order k args vs

example {p : Program} (link : Header.Linked library p) : Offers p .clear := by
  fail_if_success exact Nodes.empty link
  exact Nodes.clear link

example {p : Program} (link : Header.Linked library p) : Offers p .empty := Nodes.empty link

example {m : Memory} {s : Site} {xs : List Node}
    (ready : Ready m s xs) (g : Guarded m) (space : m.blocks.size + 1 + xs.length ≤ 2^31) :
    Pending s .live (drain m s xs) xs.length xs (shell m s 0) := by
  fail_if_success exact ⟨m,0,rfl,ready,True.intro,space,Nat.zero_add _,rfl⟩
  fail_if_success exact ⟨m,0,rfl,ready,g,Nat.le_refl _,Nat.zero_add _,rfl⟩
  exact ⟨m,0,rfl,ready,g,space,Nat.zero_add _,rfl⟩

-- No slot of a reachable node can be presented again as initialized storage.
example {m : Memory} {s : Site} {xs : List Node} {j : Nat}
    (h : Ready m s xs) (own : inside xs j) :
    ¬∃ b, (cleared m s xs).blocks[j]? = some (some b) := by
  rintro ⟨b,present⟩
  rw [h.clear_effect.freed j own] at present
  cases present

-- Space for just the receiver does not cover the iteration-local pointer.
example {m : Memory} {n : Node} {xs : List Node}
    (tight : m.blocks.size + 1 = 2^31) :
    ¬m.blocks.size + IntList.Action.clear.cost (n::xs) ≤ 2^31 := by
  simp only [IntList.Action.cost,List.length_cons]
  omega
end Theseus

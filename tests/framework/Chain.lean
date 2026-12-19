import Theseus.Applications.ChainLifetime
import Theseus.Applications.ChainOutput
import Theseus.Applications.ChainPublic
import Theseus.Applications.ChainResult
import Theseus.Library.IntList.Results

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

example : type_of% (@IntList.reverse_stable) := @stableTurn
example : type_of% (@IntList.reverse_no_allocation) := @reverseSilent
example : type_of% (@IntList.reverse) := @reversePath
example : type_of% (@IntList.pop_success) := @takeItem
example : type_of% (@IntList.pop_empty) := by
  intro p m s a i order args vs k
  exact @noItem m s a p i order k args vs
example : type_of% (@IntList.construct) := @make
example : type_of% (@IntList.construct_spec) := @Nodes.construct
example : type_of% (@IntList.destroy) := by
  intro p m s xs k vs
  exact @endPath m s xs k vs p
example : type_of% (@IntList.destroy_spec) := @Nodes.destroy

example {p : Program} (link : Header.Linked library p) (a : Addr) (g : Nat) (old : Int) :
    Offers p (.pop a g old) := Nodes.pop link a g old

example {s : Site} {n : Node} {xs : List Node} {g : Nat} {old : Int} :
    ¬(IntList.Action.pop n.data g old).valid s (n::xs) := by
  intro disjoint
  exact disjoint (.inr ⟨n,List.mem_cons_self,by simp [Node.data,Node.owns]⟩)

example : type_of% (@IntList.push) := @insertPath
example : type_of% (@IntList.invoke_spec) := @Nodes.invoke
example : type_of% (@IntList.implementation) := @Nodes.implementation
example : type_of% (@IntList.complete) := @Nodes.complete
example : type_of% (@IntList.verified) := @Nodes.verified
example : type_of% (@IntList.safe) := @Nodes.safe
example : type_of% (@IntList.exact_result) := @Nodes.answer

example {m : Memory} (tight : m.blocks.size + 7 = 2^31) :
    ¬m.blocks.size + (IntList.Action.push 0).cost [] ≤ 2^31 := by simp [IntList.Action.cost]; omega

end Theseus

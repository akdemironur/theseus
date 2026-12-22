import Endpoint
import RefineQueue

/-! In a program linked to the queue header, borrow the output in the
same block through the checked pop adapter and release through the raw
destructor adapter. Check both storage boundaries against actual tickets. -/
noncomputable section
namespace Theseus.Tests.QueueEndpoint
open Framework Library Library.Queue Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {s : Queue.Site} {n g h j : Nat} {xs : List Int} {x : Int}
  {m : Memory} {p : Program} {b : Block}

/-- All permissions in the capacity belong to the queue, even on an empty
queue or when a caller presents a different generation of the same address. -/
theorem overlap (lt : j < n) :
    Wrapped.view.own s g n γ xs ∗ output (advance s.base j) h x γ ⊢ False := by
  rw [Wrapped.view_eq]
  dsimp only [concrete,representation,output]
  iintro ⟨⟨%q,%rep,-,A,-⟩,X⟩
  rw [← rep.extent] at lt
  ihave ⟨Y,-⟩ := slice.focus (List.getElem?_eq_getElem lt) $$ A
  unfold integer
  iapply Indexed.exclusive $$ [$Y $X]

/-- A valid output ticket in the same forward region must have the queue's
generation. It requires a strict allocation bound even beyond the borrow. -/
theorem sameBlock (live : Wrapped.view.live s n m) :
    heap γ m ∗ Wrapped.view.own s g n γ xs ∗ output (advance s.base j) h x γ ⊢
      ⌜n ≤ j ∧ g = h ∧ Range m s.base (j+1)⌝ := by
  by_cases lt : j < n
  · iintro ⟨-,A,X⟩
    ihave %bad := overlap lt $$ [$A $X]
    contradiction
  have bound := Wrapped.view.range live
  obtain ⟨b,present,ty,none,_⟩ := bound.allocated
  rw [Wrapped.view_eq]
  dsimp only [concrete,representation,output]
  iintro ⟨W,⟨%q,%rep,-,A,-⟩,X⟩
  have pos : 0 < q.cells.length := by rw [rep.extent]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) rep.head
  ihave %fst := slice.lookup (List.getElem?_eq_getElem pos) $$ [$W $A]
  unfold integer
  ihave %snd := Indexed.agreement $$ [$W $X]
  obtain ⟨b₀,left⟩ := fst
  obtain ⟨bⱼ,right⟩ := snd
  have same (c : Block) (eq : m.blocks[s.base.block]? = some (some c)) : b = c :=
    Option.some.inj (Option.some.inj (present.symm.trans eq))
  have atFirst : b = b₀ := same _ left.present
  have atOutput : b = bⱼ := same _ right.present
  subst b₀ bⱼ
  ipureintro
  refine ⟨Nat.le_of_not_lt lt,left.gen.symm.trans right.gen,bound.nz,
    ⟨b,present,ty,none,?_⟩,bound.runtime⟩
  rw [← Nat.add_assoc]
  exact right.bound

theorem onePast (present : m.blocks[s.base.block]? = some (some b))
    (limit : s.base.index + n = b.size) :
    heap γ m ∗ output (advance s.base n) h x γ ⊢ False := by
  unfold output integer
  iintro ⟨W,X⟩
  ihave %slot := Indexed.agreement $$ [$W $X]
  obtain ⟨c,target⟩ := slot
  have eq : b = c := Option.some.inj (Option.some.inj (present.symm.trans target.present))
  subst c
  exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq limit.symm) target.bound)

theorem linked (link : Header.Linked Queue.library p) : Contract p Wrapped.view := by
  have base : Queue.Spec p Wrapped.view := by
    rw [Wrapped.view_eq]
    exact Queue.implementation link
  have via := RefineQueue.linked link
  exact useQueue {base with pop := via.1, destroy := via.2}

theorem clientA : Contract Queue.clientA Wrapped.view := linked Queue.linkA
theorem clientB : Contract Queue.clientB Wrapped.view := linked Queue.linkB

end Theseus.Tests.QueueEndpoint

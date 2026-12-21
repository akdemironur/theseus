import tests.framework.PhysicalSearch
import tests.framework.PhysicalDrain

/-! The alias test uses the physical address. Distinct spellings or a
different generation on the proposed claim do not evade an update.
The guard table compares all candidates, including successor keys. -/
namespace Theseus.Tests.PhysicalControls
open Framework Framework.Physical Logic Logic.Indexed Library
open JointSearch

def advance (n tag : Nat) : Row := ⟨[.spend 3],some ([.spend n],tag)⟩

def conflict (second : Row) : Table Nat Int where
  rows _ rest := match rest with
    | [] => [⟨[.spend 2],none⟩]
    | _::_ => [advance 1 1,second]
  update i _ _ tag := i+tag

theorem overlap : (conflict (advance 1 1)).cost 0 [4] = some 6 := by decide
theorem wrongCost : (conflict (advance 2 1)).cost 0 [4] = none := by decide
theorem wrongEndpoint : (conflict (advance 1 2)).cost 0 [4] = none := by decide
theorem wrongGuard : (conflict ⟨[.spend 3],none⟩).cost 0 [4] = none := by decide

theorem unpaid (w : Search.Window D) (m : Memory) (i : Nat) (xs : List Int) :
    (PhysicalSearch.table w m).cost i (w.key::xs) ≠ some 2 := by
  rw [(PhysicalSearch.costs w m i xs).2.1]
  decide

theorem wrongRead {m : Memory} {a : Addr} {g : Nat} (dead : m.blocks[a.block]? = some none) :
    ¬ ∃ b v t, Slot m a b g t .live v := by
  rintro ⟨b,v,t,slot⟩
  rw [slot.present] at dead
  cases dead

theorem staleGeneration {a : Addr} {m out : Memory} {b : Block} {g : Nat} {xs : List Atom}
    (old : m.blocks[a.block]? = some (some b)) (wrong : g ≠ b.generation)
    (use : (a,g) ∈ reads xs ∨ (a,g) ∈ writes xs) : ¬Edits m out xs := by
  intro proof
  obtain ⟨c,hc,eq⟩ := proof.support use
  cases Option.some.inj (Option.some.inj (hc.symm.trans old))
  exact wrong eq.symm

theorem aliasedWrite (a : Addr) (g : Nat) :
    keep [.write a g] [.cell a,.block a.block] = [] ∧
      rebuild [.write a g] [.cell a,.block a.block] = [.cell a,.block a.block] := by
  simp [keep,rebuild,Projection.blocked,writes,released,affected]

theorem otherIndex (j i k g : Nat) (ne : k ≠ i) :
    keep [.write ⟨j,i⟩ g] [.cell ⟨j,k⟩,.block j] = [.cell ⟨j,k⟩] := by
  simp [keep,Projection.blocked,writes,released,affected,ne]

theorem reclaimed (j i : Nat) :
    keep [.release j] [.cell ⟨j,i⟩,.block j] = [] := by
  simp [keep,Projection.blocked,writes,released,affected]

open PhysicalSearch in
theorem scanReads (w : Search.Window D) (m : Memory) (i j : Nat) (xs : List Int) :
    reads ((table w m).guard ⟨i,[],j⟩) =
      [((left w m).field,0),((right w m i).field,0)] ∧
    reads ((table w m).guard ⟨i,w.key::xs,j⟩) =
      [((left w m).field,0),((right w m i).field,0),((left w m).field,0),
       (w.owner.addr i,w.owner.generation),(key w m,generation m (key w m))] := by
  refine ⟨rfl,?_⟩
  simp only [Table.guard,table,↓reduceIte]
  rfl

open PhysicalSearch in
theorem scanShell (w : Search.Window D) (m : Memory) (i : Nat) :
    let edits := PhysicalSearch.comparison w m i ++ current w m i ++ increment w m
    let base := m.blocks.size
    keep edits (shell base 4) =
      [.block base,.block (base+2),.block (base+3)] ∧
    rebuild edits (shell base 4) = [.block (base+1)] := by
  simp only [shell,List.range',List.map_cons,List.map_nil,keep,rebuild,List.filter_cons,List.filter_nil]
  simp [Projection.blocked,affected,writes,released,
    PhysicalSearch.comparison,current,increment,left,Applications.Seek.Objects.left,Search.Frame.cursor]
  omega

open PhysicalDrain in
theorem drainShell {m : Memory} {s : IntList.Site} {n : IntList.Node}
    {ys : List IntList.Node} {phase : Phase} (full : IntList.Ready m s (n::ys) phase) :
    let edits := test m s ++ consume m s n
    keep edits (shell m.blocks.size 1) = [.block m.blocks.size] ∧
    rebuild edits (shell m.blocks.size 1) = [] ∧
    released edits = [n.root,n.data.block,n.next.block] := by
  have head := full.layout.bound
  have bound := full.first.layout.bound
  have away : m.blocks.size ≠ s.field.block ∧ m.blocks.size ≠ n.root ∧
      m.blocks.size ≠ n.data.block ∧ m.blocks.size ≠ n.next.block := by
    simp only [IntList.Site.field,IntList.Node.data,IntList.Node.next]
    omega
  simp only [shell,List.range',List.map_cons,List.map_nil,keep,rebuild,List.filter_cons,List.filter_nil]
  simp [Projection.blocked,affected,writes,released,
    test,consume,dropHead,away.1,away.2.1,away.2.2.1,away.2.2.2]

end Theseus.Tests.PhysicalControls

import OwnedProgressInvoke

/-! Check the identified suffix and a second live generation at the very
same endpoint as the all-choice call. Discriminate back-edge charges
from terminal fees, which are different from the scan profile. -/
noncomputable section
namespace Theseus.Tests.OwnedProgress
open Framework Framework.VC Framework.Physical Logic Logic.Indexed Library Library.IntList
open JointPartial
open JointDrain (Mark Store first remove)
open PhysicalPartial (table)
open Iris Iris.BI
local bi (IProp CppGF)

variable {m : Memory} {s : Site} {a : Addr} {key : Int} {xs : List Node}
  {γ : GName} {z : Mark m} {edits : List Atom}

theorem picked : proposal.facts = [.cap 0,.stride 1,.slots 2] ∧
    Propagation.check ⟨1,1,true⟩ proposal = false ∧
    Propagation.check ⟨2,2,true⟩ proposal = false := ⟨rfl,rfl,rfl⟩

/-- The integer division in the rank cannot observe an odd unpaid
slot. The independent payment equality must rule it out. -/
theorem oddPayment (now : Numeric xs z) :
    Propagation.rank (point xs {z with paid := z.paid+1}) = Propagation.rank (point xs z) ∧
    ¬ Numeric xs {z with paid := z.paid+1} := by
  have paid : z.paid = 2 * (xs.length - z.rest.length) := (certificate.read now.2).slots
  constructor
  · simp only [Propagation.rank,point]
    omega
  · intro changed
    have bad : z.paid+1 = 2 * (xs.length - z.rest.length) := (certificate.read changed.2).slots
    omega

theorem charges (u : Store m) (s : Site) (a : Addr) (key : Int)
    (n : Node) (ys : List Node) (miss : key ≠ n.value) :
    let T := table m s a key
    let cursor : Mark m := ⟨u,n::ys,0⟩
    T.turn u (n::ys) = some (.advance 1 1 (remove s u n ys)) ∧
    spent (T.guard cursor ++ T.body cursor) = profile.fee ∧
    released (T.guard cursor ++ T.body cursor) = [n.root,n.data.block,n.next.block] ∧
    writes (T.guard cursor ++ T.body cursor) = [(s.field,0)] := by
  intro T cursor
  simp only [T,cursor,Table.turn,Table.guard,Table.body,table,ite_eq_right miss]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem wrongFinal (u : Store m) (s : Site) (a : Addr) (n : Node) (ys : List Node) :
    let T := table m s a n.value
    T.cost u [] = some 1 ∧ T.cost u (n::ys) = some 1 ∧
    T.cost u [] ≠ some (Propagation.charge profile .exhausted) ∧
    T.cost u (n::ys) ≠ some (Propagation.charge profile .found) ∧
    T.cost u (n::ys) ≠ some 0 := by
  intro T
  have endFee : T.cost u [] = some 1 := rfl
  have hitFee : T.cost u (n::ys) = some 1 := PhysicalPartial.paidStop _ _ _ _ _
  rw [endFee,hitFee]
  decide

theorem noExtraRelease {n : Node} (survives : n ∈ z.rest)
    (done : (model γ m s xs a key).Cleanup (first m xs) z)
    (summary : Summary (table m s a key) (model γ m s xs a key) (first m xs) z edits) :
    n.root ∉ released edits := by
  intro gone
  let D := model γ m s xs a key
  have active : Ready z.state.val s z.rest := done.ready.1
  have node := active.layout.nodes n survives
  have old : n.root < D.extent := by
    change n.root < m.blocks.size
    rw [← z.state.property]
    exact (Array.getElem?_eq_some_iff.mp node.header).choose
  have bad : z.state.val.blocks[n.root]? = some none :=
    (D.priorTest z old).symm.trans (summary.edits.frame.gone n.root gone)
  rw [node.header] at bad
  cases Option.some.inj bad

open JointPartial.Witness

theorem whole (h : Initial m xs key) (γ : GName) :
    Whole γ m xs key (2*(consumed key xs).length+2) (suffix key xs) := by
  have ordinary : Object.Ordinary [] := fun _ _ => rfl
  obtain ⟨out,spec,path,update⟩ :=
    execute γ [] ordinary h.ready h.guard h.outside h.keySlot h.room
  refine ⟨out,spec,spec.size,rfl,
    spec.outside _ (Array.getElem?_eq_some_iff.mp h.frame.present).choose h.disjoint,path,?_⟩
  dsimp only [Witness.pre]
  iintro ⟨W,P,K,F⟩
  imod update $$ [$W $P] with ⟨W,P⟩
  imodintro
  iframe

theorem three (γ : GName) :
    Whole γ (populated 7) input 7 6 [Witness.z] ∧
    Whole γ (populated 9) input 9 8 [] ∧
    Whole γ vacant [] 7 2 [] :=
  ⟨whole (filled 7) γ,whole (filled 9) γ,whole empty γ⟩

theorem firstHit (γ : GName) : Whole γ (populated 1) input 1 2 input := whole (filled 1) γ

theorem immediate :
    let m := populated 1
    let i := first m input
    Numeric input i ∧ 0 < Propagation.rank (point input i) ∧
    (table m receiver ref 1).cost i.state i.rest = some 1 ∧
    (table m receiver ref 1).script i.state i.rest =
      some (PhysicalPartial.moreReads m receiver ++ PhysicalPartial.compare m receiver ref x) :=
  ⟨initial,by decide,rfl,rfl⟩

#print axioms picked
#print axioms oddPayment
#print axioms charges
#print axioms wrongFinal
#print axioms noExtraRelease
#print axioms whole
#print axioms three
#print axioms firstHit
#print axioms immediate
end Theseus.Tests.OwnedProgress

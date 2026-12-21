import PhysicalProgress
import RemoveMode

/-! Recover the exact original invocation using numeric progress at the
physical return site. Count private slots including the terminal test. -/
noncomputable section
namespace Theseus.Tests.PhysicalScan
open Framework Framework.VC Framework.Physical Logic Logic.Indexed Library Library.Search
open Applications.Seek JointSearch Iris Iris.BI
local bi (IProp CppGF)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem count {p : Program} {w : Window D} {m : Memory} {xs : List Int}
    {γ : GName} {edits : List Atom} {z : Mark}
    (ops : Operations p w locs .object m (Objects.active w locs m)) (P : Assertion)
    (link : Header.Linked library p)
    (ended : (model ops P).Finished γ (site link) (first w xs) z
      ((model ops P).answer (first w xs))) (report : Report w m xs z edits) :
    (model ops P).finalCount z = Mode.slots .object w.key xs := by
  have stopped := ended.stop.seen.checked.1
  have location : z.state = w.first + seek w.key xs :=
    (last ops P stopped).symm.trans ended.result
  have distance : z.state - w.first = seek w.key xs := by omega
  have len := report.progress
  change xs.length - (z.state - w.first) = z.rest.length at len
  have bound := (seek_first w.key xs).bound
  have lastFee : fee z = if seek w.key xs = xs.length then 2 else 3 := by
    unfold fee
    split
    · rename_i empty
      have h : z.rest = [] := List.isEmpty_iff.mp empty
      rw [h,List.length_nil] at len
      exact (ite_eq_left (by omega)).symm
    · rename_i full
      have h : z.rest ≠ [] := fun empty => full (by rw [empty]; rfl)
      have positive := List.length_pos_iff.mpr h
      exact (ite_eq_right (by omega)).symm
  change 4 + (z.paid + ((model ops P).turn z).fee) = 4 + tests w.key xs
  rw [report.paid,distance,(terminal ops P stopped).1,lastFee,tests_seek]

def Goal := ∀ {p : Program} {w : Window D} {m : Memory} {xs : List Int}
    {γ : GName} {k : Code} {vs : Stack} (_link : Header.Linked library p) (_inputs : Inputs w m)
    (_length : w.first + xs.length = w.last) (_phase : Object.Ordinary k)
    (_space : m.blocks.size + Mode.room .object xs.length ≤ 2^31),
    Invocation γ p (D.fn .object) [.loc w.base,.loc w.range] m (values γ w w.first xs) k vs
      (retained m (Mode.slots .object w.key xs) (.num (result w xs)) [] (values γ w w.first xs))

theorem invoke (arm : Templates.Facts .scan) : Goal := by
  intro p w m xs γ k vs link inputs length phase space info order stack gathered
  apply Rule.inspect (suffix inputs length)
  intro data
  have checked := originalAt (instantiated link .int4)
  have fresh := checked.shape.locals .object
  have room : m.blocks.size + 4 ≤ 2^31 := by
    simp only [Mode.room,Mode.width,Mode.extra] at space
    omega
  let ops := Objects.dictionary checked Selection.int4.layout inputs fresh room
  let P := values γ w w.first xs
  have enter := (launch (i := info) (k := k) inputs fresh (checked.search .object) gathered).trans
    (ops.start k vs)
  obtain ⟨z,_,ended,_,report,_,_,path⟩ := walk (γ := γ) (vs := vs) arm ops P link data space
    (show Object.Ordinary (tail D locs .object k) from phase)
  have done := leave (k := k) (vs := vs) ops P link z ended
  rw [ended.result] at done
  have slots := count ops P link ended report
  have transfer : heap γ m ∗ values γ w w.first xs ⊢ |==>
      (heap γ ((model ops P).publicStore z) ∗ (model ops P).owns z) :=
    ended.history.update
  have finish : heap γ ((model ops P).publicStore z) ∗ (model ops P).owns z ⊢
      heap γ ((model ops P).returned z) ∗ values γ w w.first xs :=
    ended.stop.frame
  refine Rule.lift (out := (model ops P).returned z) (exit := .value (.num (result w xs)))
    (word := []) (enter.trans (path.trans done)) ?_
  unfold retained
  iintro H
  imod transfer $$ H with H
  ihave ⟨W,R⟩ := finish $$ H
  imodintro
  iframe W R
  ipureintro
  exact ⟨rfl,rfl,by rw [JointLoop.Model.returned,slots]; rfl⟩

theorem generated : Goal := by infer_all .scan using invoke
theorem manualRank : Goal := by omit_rank .scan using invoke
theorem manualFields : Goal := by omit_fields .scan using invoke

#print axioms count
#print axioms invoke
#print axioms generated
#print axioms manualRank
#print axioms manualFields
end Theseus.Tests.PhysicalScan

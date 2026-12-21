import Theseus.Framework.PhysicalWalk
import tests.framework.PhysicalPartial
import tests.framework.partial.Witness

/-! Infer the entire sequence of writes and releases at the coupled
    site, including the final paid stop. The projections are independent
    of the output heap and of the physical induction. -/
noncomputable section
namespace Theseus.Tests.PhysicalPartial
open Framework Framework.Physical Logic Logic.Indexed Library Library.IntList
open JointPartial
open JointDrain (first remove)
open PhysicalDrain (test consume dropHead)
open Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {m : Memory} {s : Site} {a : Addr} {key : Int} {xs : List Node}

def blocks (n : Node) := [n.root,n.data.block,n.next.block]

theorem compile (u : JointDrain.Store m) (xs : List Node) (s : Site) (a : Addr) (key : Int) :
    ∃ log, (table m s a key).script u xs = some log ∧
      released log = (consumed key xs).flatMap blocks ∧
      writes log = (consumed key xs).map (fun _ => (s.field,0)) ∧
      spent log = 2*(consumed key xs).length+1 := by
  induction xs generalizing u with
  | nil => exact ⟨moreReads u.val s,rfl,rfl,rfl,rfl⟩
  | cons n xs ih =>
    let testRow := moreReads u.val s ++ compare u.val s a n
    by_cases same : key = n.value
    · refine ⟨testRow,?_,?_⟩
      · rw [Table.script]
        simp only [Table.turn,Table.guard,table,same,ite_true]
        rfl
      · rw [consumed,ite_eq_left same]
        exact ⟨rfl,rfl,rfl⟩
    · obtain ⟨tail,schedule,freed,changed,bill⟩ := ih (remove s u n xs)
      let step := testRow ++ consume u.val s n
      refine ⟨step ++ tail,?_,?_⟩
      · rw [Table.script]
        simp only [Table.turn,Table.guard,Table.body,table,ite_eq_right same]
        change Option.map (step ++ ·) ((table m s a key).script (remove s u n xs) xs) = _
        rw [schedule]
        rfl
      · rw [consumed,ite_eq_right same]
        have gone : released (step ++ tail) = blocks n ++ released tail := by
          rw [released,List.filterMap_append]
          rfl
        have write : writes (step ++ tail) = (s.field,0) :: writes tail := by
          rw [writes,List.filterMap_append]
          rfl
        have used : spent (step ++ tail) = 2 + spent tail := by
          rw [spent,List.map_append,List.sum_append]
          rfl
        rw [gone,write,used,freed,changed,bill,List.flatMap_cons,List.map_cons,List.length_cons]
        exact ⟨rfl,rfl,by omega⟩

theorem unchanged (u : JointDrain.Store m) {log : List Atom}
    (plan : (table m s a key).script u xs = some log)
    {j : Nat} (away : ¬footprint s xs j) :
    Projection.block j ∈ keep log [.block j] := by
  obtain ⟨steps,ok,freed,changed,_⟩ := compile u xs s a key
  cases Option.some.inj (ok.symm.trans plan)
  have free : j ∉ affected log := by
    rw [affected,freed,changed]
    intro hit
    apply away
    rcases List.mem_append.mp hit with write | retired
    · obtain ⟨_,mem,rfl⟩ := List.mem_map.mp write
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      exact .inl s.ownsField
    · obtain ⟨n,was,owned⟩ := List.mem_flatMap.mp retired
      refine .inr ⟨n,?_,?_⟩
      · rw [partition key xs]
        exact List.mem_append_left _ was
      · change j ∈ [n.root,n.root+1,n.root+2] at owned
        simp at owned
        unfold Node.owns
        rcases owned with rfl | rfl | rfl <;> omega
  simp [keep,Projection.blocked,free]

theorem outside {γ : GName} {log : List Atom} {last : JointDrain.Mark m}
    (summary : Summary (table m s a key) (model γ m s xs a key) (first m xs) last log)
    {j : Nat} (lt : j < m.blocks.size) (away : ¬footprint s xs j) :
    ((model γ m s xs a key).returned last).blocks[j]? = m.blocks[j]? := by
  let D := model γ m s xs a key
  have old : j < D.extent := lt
  have preserved : (D.tested last).blocks[j]? = (D.store (first m xs)).blocks[j]? :=
    summary.protect (unchanged _ summary.plan away) (by rw [D.storeSize]; omega)
  have back := (D.priorTest last old).symm.trans
    (preserved.trans (D.priorStore (first m xs) old))
  have bound : j < (D.publicStore last).blocks.size := by rw [JointLoop.Model.publicStore,D.baseSize]; exact old
  exact (Object.holes_at bound (D.finalCount last)).trans back

open JointPartial.Witness

theorem whole (h : Initial m xs key) (γ : GName) :
    Whole γ m xs key (2*(consumed key xs).length+2) (suffix key xs) := by
  let D := model γ m receiver xs ref key
  have init : D.Live (first m xs) := start h.ready h.guard h.outside h.keySlot h.room
  have check : Physical.Checked (table m receiver ref key) D γ site := verified
  have ordinary : Object.Ordinary [] := fun _ _ => rfl
  obtain ⟨last,log,finish,summary,done,run⟩ := check.walk (vs := []) (k := tail []) init ordinary
  obtain ⟨same,spec⟩ := endpoint done
  have keep := outside summary (Array.getElem?_eq_some_iff.mp h.frame.present).choose h.disjoint
  refine ⟨D.returned last,spec,spec.size,rfl,keep,?_,?_⟩
  · intro info order args given
    have room := h.room
    have begin := enter (info := info) h.ready h.keySlot ordinary (by omega) given
    exact begin.trans (run.trans (leave last))
  · change heap γ m ∗ pre γ xs key ⊢ |==> (heap γ (D.returned last) ∗ pre γ (suffix key xs) key)
    rw [← same]
    dsimp only [Witness.pre]
    iintro ⟨W,R,K,F⟩
    have update : heap γ m ∗ representation γ receiver xs ⊢ |==> (heap γ last.state.val ∗
        representation γ receiver last.rest) := finish.history.update
    have restore : heap γ last.state.val ∗ representation γ receiver last.rest ⊢
        heap γ (D.returned last) ∗ representation γ receiver last.rest := finish.stop.frame
    imod update $$ [$W $R] with H
    ihave ⟨W,R⟩ := restore $$ H
    imodintro
    iframe

theorem three (γ : GName) :
    Whole γ (populated 7) input 7 6 [z] ∧ Whole γ (populated 9) input 9 8 [] ∧
      Whole γ vacant [] 7 2 [] :=
  ⟨whole (filled 7) γ,whole (filled 9) γ,whole empty γ⟩

theorem prefixExample :
    ∃ log, (table (populated 7) receiver ref 7).script ⟨populated 7,rfl⟩ input = some log ∧
      released log = [5,6,7,8,9,10] ∧ writes log = [(receiver.field,0),(receiver.field,0)] ∧
      spent log = 5 :=
  compile (m := populated 7) ⟨populated 7,rfl⟩ input receiver ref 7

#print axioms compile
#print axioms unchanged
#print axioms outside
#print axioms whole
#print axioms three
#print axioms prefixExample

end Theseus.Tests.PhysicalPartial

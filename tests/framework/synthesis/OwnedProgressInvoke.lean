import OwnedProgressWalk
import tests.framework.PhysicalPrefix

/-! Derive the public count from the final numeric projection. Read
releases and outside-frame evidence from the physical edit summary.
Use the same endpoint for execution and ownership return. -/
noncomputable section
namespace Theseus.Tests.OwnedProgress
open Framework Framework.VC Framework.Physical Logic Logic.Indexed Library Library.IntList
open JointPartial
open JointDrain (Mark first)
open PhysicalPartial (table)
open Iris Iris.BI
local bi (IProp CppGF)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {m : Memory} {s : Site} {a : Addr} {xs : List Node}
  {g : Nat} {key : Int} {γ : GName} {k : Code} {vs : Stack}
  {z : Mark m} {edits : List Atom}

theorem count (done : (model γ m s xs a key).Cleanup (first m xs) z)
    (report : Report s a key xs z edits) :
    z.rest = suffix key xs ∧ (model γ m s xs a key).finalCount z =
      2*(consumed key xs).length+2 := by
  let D := model γ m s xs a key
  have rest : z.rest = suffix key xs := by
    refine Eq.trans ?_ (show suffix key z.rest = suffix key xs from done.result)
    rcases report.stop with empty|⟨n,ys,matchHead,same⟩
    · rw [empty]; rfl
    · rw [matchHead,suffix,ite_eq_left same]
  have terminal : (D.turn z).fee = 1 := by
    have read := report.last
    rw [(PhysicalPartial.matchesPlan (γ := γ) (xs := xs)).cost] at read
    exact (D.chargeStop done.stopped).symm.trans (Option.some.inj read)
  have len := congrArg List.length (partition key xs)
  rw [List.length_append,← rest] at len
  have paid := report.paid
  refine ⟨rest,?_⟩
  change 1+(z.paid+(D.turn z).fee) = _
  omega

/-- The removal proof uses the released block identities from the actual
script. No receipt for a different prefix can establish this projection. -/
theorem releasedAt
    (summary : Summary (table m s a key) (model γ m s xs a key) (first m xs) z edits)
    (frame : Frame ((model γ m s xs a key).store (first m xs))
      ((model γ m s xs a key).tested z) edits)
    (ready : Ready m s xs) {j : Nat} (insidePrefix : inside (consumed key xs) j) :
    ((model γ m s xs a key).returned z).blocks[j]? = some none := by
  let D := model γ m s xs a key
  obtain ⟨log,schedule,freed,_,_⟩ :=
    PhysicalPartial.compile (m := m) ⟨m,rfl⟩ xs s a key
  have same : log = edits := Option.some.inj (schedule.symm.trans summary.plan)
  obtain ⟨n,mem,own⟩ := insidePrefix
  have listed : j ∈ released edits := by
    rw [← same,freed]
    refine List.mem_flatMap.mpr ⟨n,mem,?_⟩
    simp [PhysicalPartial.blocks,Node.data,Node.next]
    unfold Node.owns at own
    omega
  have present : n ∈ xs := by
    rw [partition key xs]
    exact List.mem_append_left _ mem
  have old : j < D.extent := ready.layout.owned (.inr ⟨n,present,own⟩)
  have before : j < (D.publicStore z).blocks.size := by
    rw [JointLoop.Model.publicStore,D.baseSize]
    exact old
  exact (Object.holes_at before (D.finalCount z)).trans
    ((D.priorTest z old).symm.trans (frame.gone j listed))

theorem execute {b : Block} (γ : GName) (vs : Stack)
    (ordinary : Object.Ordinary k) (ready : Ready m s xs) (guard : Guarded m)
    (apart : ¬footprint s xs a.block) (slot : Slot m a b g .int .live (.num key))
    (room : m.blocks.size + (2*(consumed key xs).length+2) ≤ 2^31) :
    ∃ out, Result m out s xs key ∧
      (∀ info order args, gather order args = ([.ptr s.loc,.loc a],vs) →
        To JointPartial.program (.live (.invoke info drainDecl.key order :: k) args m)
          (.live k (.unit::vs) out)) ∧
      iprop(heap γ m ∗ representation γ s xs ⊢ |==>
        (heap γ out ∗ representation γ s (suffix key xs))) := by
  let D := model γ m s xs a key
  have init : D.Live (first m xs) := live ready guard apart slot room
  obtain ⟨z,edits,finish,summary,report,done,frame,path⟩ :=
    walk (vs := vs) (k := tail k) init ordinary
  obtain ⟨last,size⟩ := count done report
  have finalReady : Ready z.state.val s z.rest := done.ready.1
  have after : Ready (D.returned z) s z.rest :=
    finalReady.transport (fun _ mem => Object.holes_at (finalReady.layout.owned mem) _)
      finalReady.runtime
  refine ⟨D.returned z,?_,?_,?_⟩
  · refine ⟨last ▸ after,done.scopes,done.total.trans (congrArg (m.blocks.size + ·) size),
      done.bound,done.locals,done.dead,fun _ => PhysicalPartial.outside summary,
      fun _ => releasedAt summary frame ready,?_⟩
    rintro j ⟨n,mem,own⟩
    exact done.kept n (last ▸ mem) j own
  · intro info order args given
    have begin := enter (info := info) ready slot ordinary (by omega) given
    exact begin.trans (path.trans (leave z))
  · rw [← last]
    have update : heap γ m ∗ representation γ s xs ⊢ |==>
        (heap γ z.state.val ∗ representation γ s z.rest) := finish.history.update
    have restore : heap γ z.state.val ∗ representation γ s z.rest ⊢
        heap γ (D.returned z) ∗ representation γ s z.rest := finish.stop.frame
    iintro H
    imod update $$ H with H
    imodintro
    iapply restore $$ H

theorem generated (ordinary : Object.Ordinary k) (enabled : concrete.live m s xs)
    (apart : ¬footprint s xs a.block)
    (room : m.blocks.size + (2*(consumed key xs).length+2) ≤ 2^31) :
    Invocation γ JointPartial.program drainDecl.key [.ptr s.loc,.loc a] m
      iprop(representation γ s xs ∗ integer γ a g key) k vs
      (JointPartial.post γ m s xs a g key) := by
  intro info order args given
  have see : heap γ m ∗ (representation γ s xs ∗ integer γ a g key) ⊢ ⌜Ready m s xs⌝ := by
    iintro ⟨W,P,-⟩
    iapply representation.ready enabled.1 $$ [$W $P]
  have loan : heap γ m ∗ (representation γ s xs ∗ integer γ a g key) ⊢
      ⌜∃ b, Slot m a b g .int .live (.num key)⌝ := by
    iintro ⟨W,-,K⟩
    iapply Indexed.agreement $$ [$W $K]
  apply Rule.inspect see
  intro ready
  apply Rule.inspect loan
  rintro ⟨b,slot⟩
  obtain ⟨out,spec,path,change⟩ := execute γ vs ordinary ready enabled.2.1 apart slot room
  refine Rule.lift (out := out) (exit := .value .unit) (word := []) (path info order args given) ?_
  dsimp only [JointPartial.post]
  iintro ⟨W,P,K⟩
  imod change $$ [$W $P] with ⟨W,P⟩
  imodintro
  iframe W P K
  ipureintro
  exact ⟨rfl,rfl,spec.ready.live (spec.dead 0 enabled.2.1),spec⟩

#print axioms count
#print axioms releasedAt
#print axioms execute
#print axioms generated
end Theseus.Tests.OwnedProgress

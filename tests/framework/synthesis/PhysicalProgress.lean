import PhysicalScan

/-! The single all-choice traversal. Its rank is measured by the numeric
cursor. Its remaining charge is computed from the physical effect table. -/
noncomputable section
namespace Theseus.Tests.PhysicalScan
open Framework Framework.VC Framework.Physical Logic Logic.Indexed Library Library.Search
open Applications.Seek JointSearch Iris

variable {p : Program} {w : Window D} {m : Memory} {γ : GName}
  {xs : List Int} {k : Code} {vs : Stack}

set_option maxHeartbeats 2000000 in
theorem walk (arm : Templates.Facts .scan)
    (ops : Operations p w locs .object m (Objects.active w locs m)) (P : Assertion)
    (link : Header.Linked library p) (data : Suffix w m w.first xs)
    (space : m.blocks.size + Mode.room .object xs.length ≤ 2^31)
    (phase : Object.Ordinary k) :
    let M := model ops P
    let a := first w xs
    ∃ z edits, M.Finished γ (site link) a z (M.answer a) ∧
      Summary (PhysicalSearch.table w m) M a z edits ∧ Report w m xs z edits ∧
      M.Cleanup a z ∧ Frame (M.store a) (M.tested z) edits ∧
      To p (.live (loopTest (site link).test (site link).body .skip ++ k) vs (M.store a))
        (.live k vs (M.tested z)) := by
  intro M a
  let T := PhysicalSearch.table w m
  let check : Physical.Checked T M γ (site link) := PhysicalSearch.verified ops P link
  have begins : M.Live a := start ops P data space
  let inv := fun z u => M.plan.Live z u ∧ M.Prefix γ a z ∧
    Accumulated T M a z ∧ Numeric arm w xs z
  let done := fun answer v => ∃ z edits, M.Finished γ (site link) a z answer ∧
    v = M.tested z ∧ T.script a.state a.rest = some edits ∧
    Edits (M.store a) v edits ∧ Numeric arm w xs z
  have begin : inv a (M.store a) :=
    ⟨begins,JointLoop.Model.Prefix.initial,fun h e => ⟨_,h,e⟩,initial _⟩
  let measure := fun z => Propagation.rank (point w xs z)
  have run := While.account (p := p) (test := (site link).test) (body := (site link).body)
    (vs := vs) inv measure (bill w m) M.answer M.plan.tested done phase begin
  have guard : ∀ z u, inv z u →
      ∃ b v, M.plan.tested z u b v ∧ OrdinaryEval p (site link).test u (boolean b) v := by
    rintro z u ⟨live,_⟩
    have eq : u = M.store z := live.holds.2
    subst u
    exact ⟨_,_,⟨rfl,rfl⟩,check.laws.guard z live⟩
  have step : ∀ z u v, inv z u → M.plan.tested z u true v →
      ∃ t out, CheckedExec p (site link).body v out ∧ inv t out ∧ measure t < measure z ∧
        M.answer t = M.answer z ∧ out.blocks.size + bill w m t = u.blocks.size + bill w m z := by
    rintro z u v ⟨live,history,acc,now⟩ test
    have eq : u = M.store z := live.holds.2
    subst u
    obtain ⟨t,edge⟩ := M.enabled (z := z) test.1
    have seen : M.plan.Seen z (M.store z) true v := ⟨live,test⟩
    obtain ⟨_,joint,balance⟩ := check.advance (t := t) (w := M.store t) ⟨seen,edge,rfl⟩
    obtain ⟨next,drop⟩ := advance ops P arm now edge
    refine ⟨_,_,joint.body,⟨joint.remaining,history.advance joint,
      acc.extend check live edge,next⟩,drop,joint.stable,?_⟩
    change (M.store t).blocks.size + (T.cost t.state t.rest).getD 0 =
      (M.store z).blocks.size + (T.cost z.state z.rest).getD 0
    rw [check.matchesPlan.cost,check.matchesPlan.cost] at balance ⊢
    exact Option.some.inj balance
  have exit : ∀ z u v, inv z u → M.plan.tested z u false v →
      done (M.answer z) v ∧ v.blocks.size = u.blocks.size + bill w m z := by
    rintro z u v ⟨live,history,acc,now⟩ test
    have hu : u = M.store z := live.holds.2
    have hv : v = M.tested z := test.2
    subst u v
    have seen : M.plan.Seen z (M.store z) false (M.tested z) := ⟨live,test⟩
    obtain ⟨frame,stop,cost⟩ := check.stop seen
    obtain ⟨edits,plan,relation⟩ := acc (check.matchesPlan.last test.1) (check.guard z live)
    refine ⟨⟨_,_,⟨stop,history,rfl⟩,rfl,plan,relation,now⟩,?_⟩
    change (M.tested z).blocks.size = (M.store z).blocks.size + (T.cost z.state z.rest).getD 0
    rw [cost,Option.getD_some]
    have size := frame.size
    omega
  obtain ⟨_,⟨z,edits,ended,rfl,plan,relation,now⟩,paid,path⟩ := run guard step exit
  change (M.tested z).blocks.size = (M.store a).blocks.size + (T.cost a.state a.rest).getD 0 at paid
  rw [check.matchesPlan.cost] at paid
  have charge : spent edits = M.slots a := Nat.add_left_cancel (relation.frame.size.symm.trans paid)
  have summary : Summary T M a z edits :=
    ⟨plan,by rw [charge,check.matchesPlan.cost]; rfl,relation,charge⟩
  exact ⟨z,edits,ended,summary,account ops P link now summary ended.stop,
    check.laws.cleanup begins ended paid,relation.frame,path⟩

#print axioms walk
end Theseus.Tests.PhysicalScan

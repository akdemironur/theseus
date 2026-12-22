import OwnedProgress

/-! Each step couples the numeric descent to a paid physical transition
and the ownership exchange. The terminal guard also edits the store. -/
noncomputable section
/-! Establish drain_until's actual primitive executions from local charges.
    The table, live input, selected program and public result are unchanged.
    No formula for the length or payment of the consumed prefix is used. -/
namespace Theseus.Tests.LocalPrimitive
open Framework Framework.Physical Logic Logic.Indexed Library Library.IntList
open JointPartial Iris
open PhysicalPartial (table)

variable {m : Memory} {s : Site} {a : Addr}

section
variable {xs : List Node} {key : Int} {γ : GName}
  {z t : JointDrain.Mark m}

theorem guardRun (live : (model γ m s xs a key).Live z) :
    let D := model γ m s xs a key
    OrdinaryEval program condition (D.store z) (boolean (D.turn z).flag) (D.tested z) := by
  rcases z with ⟨u,ys,j⟩
  intro D
  have room := (model γ m s xs a key).guardRoom live
  rw [fee] at room
  dsimp only [D]
  rw [JointLoop.Model.tested,flag,fee]
  obtain ⟨_,_,slot⟩ := live.owns.2.2
  exact guardPath (m := u.val) (j := j) live.owns.1 live.owns.2.1 slot room

theorem bodyRun (live : (model γ m s xs a key).Live z)
    (move : (model γ m s xs a key).Move z t) :
    let D := model γ m s xs a key
    CheckedExec program iteration (D.tested z) (D.store t) := by
  intro D
  have room := D.moveRoom live move
  have paid := D.movePaid move
  obtain ⟨u,n,ys,j,rfl,rfl,_⟩ := JointPartial.shape move
  dsimp only [D] at room paid ⊢
  rw [fee] at paid
  have one : (model γ m s xs a key).bodyFee ⟨u,n::ys,j⟩ = 1 :=
    Nat.add_left_cancel (n := j+1) paid.symm
  rw [one] at room
  rw [JointLoop.Model.tested,fee,JointLoop.Model.store,Method.padded_add] at room ⊢
  exact fun k vs _ => bodyPath (j := j+1) (n := n) (xs := ys) live.owns.1 room k vs

theorem laws : (model γ m s xs a key).Laws γ site := by
  refine ⟨?_,?_,fun _ live => guardRun live,fun _ _ live move => bodyRun live move,?_,?_,?_,?_⟩
  · intro z live
    exact (show Ready z.state.val s z.rest from live.owns.1).runtime
  · intro z live x mem i own
    have ready : Ready z.state.val s z.rest := live.owns.1
    exact ready.layout.present (.inr ⟨x,mem,own⟩)
  · intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl,_⟩ := JointPartial.shape move
    exact ⟨fun x hx => live.holds.1.1 x (.tail _ hx),live.holds.1.2⟩
  · intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl,_⟩ := JointPartial.shape move
    have h : Ready u.val s (n::ys) := live.owns.1
    obtain ⟨b,g,slot⟩ := live.owns.2.2
    have away : ¬footprint s (n::ys) a.block := by
      rintro (hs|⟨x,hx,own⟩)
      · exact live.holds.1.2 (.inl hs)
      · exact live.holds.1.2 (.inr ⟨x,live.holds.1.1 x hx,own⟩)
    exact ⟨h.detach,h.detach_guard live.owns.2.1,
      b,g,slot.transport (JointDrain.unchanged away) h.detach.runtime⟩
  · intro z t _ move
    obtain ⟨u,n,ys,j,rfl,rfl,ne⟩ := JointPartial.shape move
    change suffix key ys = suffix key (n::ys)
    rw [suffix,ite_eq_right ne]
  · intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl,_⟩ := JointPartial.shape move
    have change := JointDrain.exchange (u := u) (n := n) (ys := ys) (s := s) (phase := .live)
      (xs := xs) (j := j) (γ := γ) live.owns.1 live.holds.1.1
    exact ⟨change.scopes,change.update,change.gone,change.staysDead,change.kept,change.outside⟩

end

theorem verified {key : Int} {xs : List Node} {γ : GName} :
    Physical.Checked (table m s a key) (model γ m s xs a key) γ site := by
  refine ⟨LocalPrimitive.laws,PhysicalPartial.matchesPlan,?_,?_⟩
  · rintro ⟨u,ys,j⟩ live
    have ready : Ready u.val s ys := live.owns.1
    have run := PhysicalPartial.guard (j := j) (a := a) ready
    rw [JointLoop.Model.tested,fee]
    cases ys with
    | nil => exact run
    | cons x tail =>
      obtain ⟨_,_,slot⟩ := live.owns.2.2
      have next := PhysicalPartial.comparison (j := j+1) ready slot
      change Edits (Method.padded (active u.val s a j) 1)
        (Method.padded (active u.val s a j) 1) _ at next
      by_cases eq : key = x.value <;>
        simp only [Table.guard,table,eq,↓reduceIte] <;> exact run.thenDo next
  · intro z t live edge
    obtain ⟨u,n,ys,j,rfl,rfl,miss⟩ := JointPartial.shape edge
    have ready : Ready u.val s (n::ys) := live.owns.1
    rw [JointLoop.Model.tested,fee]
    simp only [Table.body,table,miss,↓reduceIte]
    exact PhysicalDrain.consumeEdits (j := j+1) (arg := .ref keyId a)
      (show keyId ≠ "this" by decide) rfl ready

end Theseus.Tests.LocalPrimitive

namespace Theseus.Tests.OwnedProgress
open Framework Framework.VC Framework.Physical Logic Logic.Indexed Library Library.IntList
open JointPartial Iris
open JointDrain (Mark first)
open PhysicalPartial (table)

variable {m : Memory} {s : Site} {a : Addr} {key : Int} {xs : List Node}
  {γ : GName} {z : Mark m} {edits : List Atom} {k : Code} {vs : Stack}

def bill (s : Site) (a : Addr) (key : Int) (z : Mark m) :=
  ((table m s a key).cost z.state z.rest).getD 0

structure Report (s : Site) (a : Addr) (key : Int) (xs : List Node) (z : Mark m)
    (edits : List Atom) : Prop where
  distance : Propagation.rank (point xs z) = z.rest.length
  paid : z.paid = 2 * (xs.length - z.rest.length)
  stop : z.rest = [] ∨ ∃ n ys, z.rest = n::ys ∧ key = n.value
  last : (table m s a key).cost z.state z.rest = some 1
  guard : spent ((table m s a key).guard z) = 1
  total : spent edits = z.paid + 1

theorem account (now : Numeric xs z)
    (summary : Summary (table m s a key) (model γ m s xs a key) (first m xs) z edits)
    (stop : (model γ m s xs a key).Stop γ site z
      ((model γ m s xs a key).store z) ((model γ m s xs a key).tested z))
    (frame : Frame ((model γ m s xs a key).store z) ((model γ m s xs a key).tested z)
      ((table m s a key).guard z)) :
    Report s a key xs z edits := by
  let D := model γ m s xs a key
  have stride : z.paid/2 = 1*(xs.length-z.rest.length) := (certificate.read now.2).stride
  have no := stop.seen.checked.1
  have billed : D.slots z = 1 := (D.chargeStop no).trans (fee z)
  refine ⟨?_,(certificate.read now.2).slots,?_,?_,?_,?_⟩
  · have le := now.1
    change xs.length - z.paid/2 = z.rest.length
    omega
  · rw [flag] at no
    cases h : z.rest with
    | nil => exact .inl rfl
    | cons n ys =>
      rw [h] at no
      exact .inr ⟨n,ys,rfl,by simpa [keepGoing] using no⟩
  · rw [(PhysicalPartial.matchesPlan (γ := γ) (xs := xs)).cost]
    exact congrArg some billed
  · have size := frame.size
    rw [JointLoop.Model.tested,Method.padded_size,fee] at size
    exact Nat.add_left_cancel size.symm
  · have size := summary.edits.frame.size
    rw [JointLoop.Model.tested,Method.padded_size,JointLoop.Model.storeSize,
      JointLoop.Model.storeSize,fee] at size
    simpa [first,Nat.add_assoc] using size.symm

set_option maxHeartbeats 2000000 in
theorem walk (begins : (model γ m s xs a key).Live (first m xs))
    (phase : Object.Ordinary k) :
    let D := model γ m s xs a key
    let i := first m xs
    ∃ z edits, D.Finished γ site i z (D.answer i) ∧
      Summary (table m s a key) D i z edits ∧ Report s a key xs z edits ∧
      D.Cleanup i z ∧ Frame (D.store i) (D.tested z) edits ∧
      To JointPartial.program (.live (loopTest site.test site.body .skip ++ k) vs (D.store i))
        (.live k vs (D.tested z)) := by
  intro D i
  let T := table m s a key
  let check : Physical.Checked T D γ site := LocalPrimitive.verified
  let inv := fun z u => D.plan.Live z u ∧ D.Prefix γ i z ∧ Accumulated T D i z ∧ Numeric xs z
  let done := fun answer v => ∃ z log, D.Finished γ site i z answer ∧ v = D.tested z ∧
    T.script i.state i.rest = some log ∧ Edits (D.store i) v log ∧ Numeric xs z ∧
    Frame (D.store z) v (T.guard z)
  have begin : inv i (D.store i) :=
    ⟨begins,JointLoop.Model.Prefix.initial,fun h e => ⟨_,h,e⟩,initial⟩
  let rank := fun z => Propagation.rank (point xs (m := m) z)
  have run := While.account (p := JointPartial.program) (test := site.test) (body := site.body)
    (vs := vs) inv rank (bill s a key) D.answer D.plan.tested done phase begin
  have guard : ∀ z u, inv z u →
      ∃ b v, D.plan.tested z u b v ∧ OrdinaryEval JointPartial.program site.test u (boolean b) v := by
    rintro z u ⟨here,_⟩
    have eq : u = D.store z := here.holds.2
    subst u
    exact ⟨_,_,⟨rfl,rfl⟩,check.laws.guard z here⟩
  have step : ∀ z u v, inv z u → D.plan.tested z u true v →
      ∃ t out, CheckedExec JointPartial.program site.body v out ∧ inv t out ∧ rank t < rank z ∧
        D.answer t = D.answer z ∧ out.blocks.size + bill s a key t = u.blocks.size + bill s a key z := by
    rintro z u v ⟨here,history,acc,now⟩ test
    have eq : u = D.store z := here.holds.2
    subst u
    obtain ⟨t,edge⟩ := D.enabled (z := z) test.1
    have seen : D.plan.Seen z (D.store z) true v := ⟨here,test⟩
    obtain ⟨_,joint,fees⟩ := check.advance (t := t) (w := D.store t) ⟨seen,edge,rfl⟩
    obtain ⟨next,drop⟩ := advance now edge
    refine ⟨_,_,joint.body,⟨joint.remaining,history.advance joint,
      acc.extend check here edge,next⟩,drop,joint.stable,?_⟩
    change (D.store t).blocks.size + (T.cost t.state t.rest).getD 0 =
      (D.store z).blocks.size + (T.cost z.state z.rest).getD 0
    rw [check.matchesPlan.cost,check.matchesPlan.cost] at fees ⊢
    exact Option.some.inj fees
  have exit : ∀ z u v, inv z u → D.plan.tested z u false v →
      done (D.answer z) v ∧ v.blocks.size = u.blocks.size + bill s a key z := by
    rintro z u v ⟨here,history,acc,now⟩ test
    have hu : u = D.store z := here.holds.2
    have hv : v = D.tested z := test.2
    subst u v
    have seen : D.plan.Seen z (D.store z) false (D.tested z) := ⟨here,test⟩
    obtain ⟨frame,stop,cost⟩ := check.stop seen
    obtain ⟨edits,plan,relation⟩ := acc (check.matchesPlan.last test.1) (check.guard z here)
    refine ⟨⟨_,_,⟨stop,history,rfl⟩,rfl,plan,relation,now,frame⟩,?_⟩
    change (D.tested z).blocks.size = (D.store z).blocks.size + (T.cost z.state z.rest).getD 0
    rw [cost,Option.getD_some]
    have size := frame.size
    omega
  obtain ⟨_,⟨z,log,ended,rfl,plan,relation,now,last⟩,paid,path⟩ := run guard step exit
  change (D.tested z).blocks.size = (D.store i).blocks.size + (T.cost i.state i.rest).getD 0 at paid
  rw [check.matchesPlan.cost] at paid
  have charge : spent log = D.slots i := Nat.add_left_cancel (relation.frame.size.symm.trans paid)
  have summary : Summary T D i z log :=
    ⟨plan,by rw [charge,check.matchesPlan.cost]; rfl,relation,charge⟩
  exact ⟨z,log,ended,summary,account now summary ended.stop last,
    check.laws.cleanup begins ended paid,relation.frame,path⟩

#print axioms account
#print axioms walk
end Theseus.Tests.OwnedProgress

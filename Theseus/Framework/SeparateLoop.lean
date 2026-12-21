import Theseus.Framework.JointLoop

/-! Independent passes for the same selected loop. The numeric fold
    inspects only the two primitive decision functions. The resource
    pass takes a runtime proof and one-step representation changes.
    Neither pass is supplied with the other's output. The driver combines
    their results only after both have closed their own obligations. -/
noncomputable section
namespace Theseus.Framework.SeparateLoop
open VC JointLoop Library Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {σ α β : Type} {D : Model σ α β}
  {start z t : Cursor σ α} {u v w : Memory} {γ : GName}
  {p : Program} {site : Site p} {k : Code} {vs : Stack}

/-- Compute a slot budget without consulting a store, a representation
    or a traversal proof. Each branch is determined by the input. -/
def budget (empty : σ → Nat) (decide : σ → α → List α → Decision σ) :
    List α → σ → Nat
  | [], q => empty q
  | x::xs, q =>
    match decide q x xs with
    | .stop test => test
    | .advance test body next => test + (body + budget empty decide xs next)

theorem budget_eq (D : Model σ α β) (xs : List α) (q : σ) :
    budget D.empty D.decide xs q = D.cost q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [budget,Model.cost]
    cases D.decide q x xs with
    | stop => rfl
    | advance => simp only [ih,Nat.add_assoc]

structure Costs (D : Model σ α β) : Prop where
  balance : ∀ {z u v t w}, D.plan.Advanced z u v t w →
    w.blocks.size + D.slots t = u.blocks.size + D.slots z
  terminal : ∀ {z u v}, D.plan.Seen z u false v →
    v.blocks.size = u.blocks.size + D.slots z

theorem inferCosts (D : Model σ α β) : Costs D := by
  constructor
  · intro z u v t w edge
    have hu : u = D.store z := edge.holds.2
    have hw : w = D.store t := edge.change.2
    have move : D.Move z t := edge.change.1
    rw [hu,hw]
    cases move with
    | step selected =>
      simp only [Model.store,Method.padded_size,D.localSize,Model.slots,← budget_eq,
        budget,selected,Nat.add_assoc]
  · intro z u v seen
    have hu : u = D.store z := seen.holds.2
    have hv : v = D.tested z := seen.checked.2
    have no : (D.turn z).flag = false := seen.checked.1
    rw [hu,hv,Model.tested,Method.padded_size,Model.slots,← budget_eq]
    rcases z with ⟨q,_|⟨x,xs⟩,j⟩
    · rfl
    · change (D.decide q x xs).flag = false at no
      simp only [Model.turn,budget]
      cases selected : D.decide q x xs with
      | stop => rfl
      | advance => rw [selected] at no; cases no

/-- The terminal frame is meaningful for any padding, independently
    of whether the payment inferred by the numeric pass is correct. -/
structure Restored (D : Model σ α β) (γ : GName) (z : Cursor σ α) (u v : Memory) : Prop where
  old : ∀ j, j < D.extent → v.blocks[j]? = (D.publicStore z).blocks[j]?
  retire : ∀ j, u.blocks.size ≤ j → j < v.blocks.size → v.blocks[j]? = some none
  frame : heap γ (D.publicStore z) ∗ D.owns z ⊢ heap γ (D.returned z) ∗ D.owns z

structure Resources (D : Model σ α β) (γ : GName) : Prop where
  advance : ∀ {z u v t w}, D.plan.Advanced z u v t w → D.Ownership γ z u v t w
  restore : ∀ {z u v}, D.plan.Seen z u false v → Restored D γ z u v

/-- This projection forgets every operation proof except the runtime
    and representation premises. It does not take an exact balance,
    a terminal payment or a proof of a joint edge. -/
structure Local (D : Model σ α β) (γ : GName) : Prop where
  runtime : ∀ z, D.Live z → (D.publicStore z).constantFloor = none
  change : ∀ z t, D.Live z → D.Move z t → D.Change γ z t

theorem localFacts (laws : D.Laws γ site) : Local D γ := ⟨laws.runtime,laws.change⟩

private theorem oldBlock (D : Model σ α β) (z : Cursor σ α) (n j : Nat) (lt : j < D.extent) :
    (Method.padded (D.store z) n).blocks[j]? = (D.publicStore z).blocks[j]? := by
  have base : j < (D.activation z.state).blocks.size := by rw [D.localSize]; omega
  have inner : j < (D.store z).blocks.size := by
    rw [Model.store,Method.padded_size]
    omega
  exact (Object.holes_at inner n).trans
    ((Object.holes_at base z.paid).trans (D.prior z.state j lt))

theorem inferResources (facts : Local D γ) : Resources D γ := by
  constructor
  · intro z u v t w edge
    have hu : u = D.store z := edge.holds.2
    have hv : v = D.tested z := edge.checked.2
    have hw : w = D.store t := edge.change.2
    subst u v w
    exact ⟨edge,facts.change z t edge.toSeen.toLive edge.change.1,
      oldBlock D z (D.turn z).fee,oldBlock D t 0⟩
  · intro z u v seen
    have hu : u = D.store z := seen.holds.2
    have hv : v = D.tested z := seen.checked.2
    subst u v
    refine ⟨oldBlock D z (D.turn z).fee,
      (Changes.holes (D.store z) (D.turn z).fee D.writes).retired,?_⟩
    apply sep_mono_left
    apply heap.transport (out := D.returned z) _ (facts.runtime z seen.toLive)
    intro j b hb
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose (D.finalCount z)).trans hb

/-- An unpriced sequence of primitive input witnesses. The ownership
    replay below works on any such sequence, including an empty one. -/
inductive Path (D : Model σ α β) (start : Cursor σ α) : Cursor σ α → Prop where
  | nil : Path D start start
  | snoc {z t : Cursor σ α} {u v w : Memory} : Path D start z → D.plan.Advanced z u v t w → Path D start t

theorem Resources.history (resources : Resources D γ) (path : Path D start z) :
    D.Prefix γ start z := by
  induction path with
  | nil => exact Model.Prefix.initial
  | @snoc z t u v w _ edge ih =>
    have step := (resources.advance edge).change
    obtain ⟨x,tail⟩ : ∃ x, z.rest = x::t.rest := by
      have move : D.Move z t := edge.change.1
      cases move
      exact ⟨_,rfl⟩
    obtain ⟨gone,split,dead⟩ := ih.split
    refine ⟨step.scopes.trans ih.scopes,fun j h => step.staysDead j (ih.dead j h),
      ⟨gone ++ [x],by simp only [split,tail,List.append_assoc,List.singleton_append],?_⟩,
      ?_,fun j h => (step.outside j h).trans (ih.outside j h),?_⟩
    · intro y hy j own
      rcases List.mem_append.mp hy with old|fresh
      · exact step.staysDead j (dead y old j own)
      · obtain rfl := List.mem_singleton.mp fresh
        exact step.gone _ tail j own
    · intro y hy j own
      exact (step.kept y hy j own).trans (ih.kept y (by rw [tail]; exact .tail _ hy) j own)
    · iintro H
      imod ih.update $$ H with H
      iapply step.update $$ H

/-- Common target for the independent passes, local replacements and
    the original joint route. The target fixes the complete selected
    guard and body as well as the final ownership and exact charge. -/
structure Run (D : Model σ α β) (γ : GName) (site : Site p) : Prop where
  atTest : ∀ {start k vs}, D.Live start → Object.Ordinary k →
    ∃ z, D.Finished γ site start z (D.answer start) ∧
      (D.tested z).blocks.size = (D.store start).blocks.size + D.slots start ∧
      To p (.live (loopTest site.test site.body .skip ++ k) vs (D.store start))
        (.live k vs (D.tested z))

/-- The operational part of the primitive effects. This view has no
    representation exchange, terminal frame or ownership replay. -/
structure Operational (D : Model σ α β) (site : Site p) : Prop where
  guard : ∀ z, D.Live z →
    OrdinaryEval p site.test (D.store z) (boolean (D.turn z).flag) (D.tested z)
  body : ∀ z t, D.Live z → D.Move z t → CheckedExec p site.body (D.tested z) (D.store t)
  inv : ∀ z t, D.Live z → D.Move z t → D.inv t
  support : ∀ z t, D.Live z → D.Move z t → D.ready t.state t.rest
  answer : ∀ z t, D.Live z → D.Move z t → D.answer t = D.answer z

theorem operations (laws : D.Laws γ site) : Operational D site :=
  ⟨laws.guard,laws.body,laws.inv,laws.support,laws.answer⟩

/-- Build the all-orders segment from the primitive operational laws
    and the numeric pass. No resource result is an input to this proof. -/
theorem Costs.execute (prices : Costs D) (laws : Operational D site) (init : D.Live start)
    (phase : Object.Ordinary k) :
    ∃ z, Path D start z ∧ D.plan.Seen z (D.store z) false (D.tested z) ∧
      D.answer z = D.answer start ∧
      (D.tested z).blocks.size = (D.store start).blocks.size + D.slots start ∧
      To p (.live (loopTest site.test site.body .skip ++ k) vs (D.store start))
        (.live k vs (D.tested z)) := by
  let valid := fun z m => D.plan.Live z m ∧ Path D start z
  let done := fun answer v => ∃ z, Path D start z ∧
    D.plan.Seen z (D.store z) false (D.tested z) ∧ D.answer z = answer ∧ v = D.tested z
  have initial : valid start (D.store start) := ⟨init,.nil⟩
  have run := While.account (p := p) (test := site.test) (body := site.body) (vs := vs)
    valid (fun z => z.rest.length) D.slots D.answer D.plan.tested done phase initial
  have guard : ∀ a u, valid a u →
      ∃ b v, D.plan.tested a u b v ∧ OrdinaryEval p site.test u (boolean b) v := by
    rintro a u ⟨live,_⟩
    have hu : u = D.store a := live.holds.2
    subst u
    exact ⟨_,_,⟨rfl,rfl⟩,laws.guard a live⟩
  have body : ∀ a u v, valid a u → D.plan.tested a u true v →
      ∃ b w, CheckedExec p site.body v w ∧ valid b w ∧ b.rest.length < a.rest.length ∧
        D.answer b = D.answer a ∧ w.blocks.size + D.slots b = u.blocks.size + D.slots a := by
    rintro a u v ⟨live,path⟩ test
    have hu : u = D.store a := live.holds.2
    have hv : v = D.tested a := test.2
    subst u v
    obtain ⟨b,move⟩ := D.enabled test.1
    have edge : D.plan.Advanced a (D.store a) (D.tested a) b (D.store b) :=
      ⟨⟨live,test⟩,move,rfl⟩
    have paid := prices.balance edge
    have next : D.Live b := ⟨⟨laws.inv a b live move,rfl⟩,laws.support a b live move,
      Nat.le_trans (Nat.le_of_eq paid) live.room⟩
    exact ⟨_,_,laws.body a b live move,⟨next,path.snoc edge⟩,
      by cases move; exact Nat.lt_succ_self _,laws.answer a b live move,paid⟩
  have finish : ∀ a u v, valid a u → D.plan.tested a u false v →
      done (D.answer a) v ∧ v.blocks.size = u.blocks.size + D.slots a := by
    rintro a u v ⟨live,path⟩ test
    have hu : u = D.store a := live.holds.2
    have hv : v = D.tested a := test.2
    subst u v
    exact ⟨⟨_,path,⟨live,test⟩,rfl,rfl⟩,prices.terminal ⟨live,test⟩⟩
  obtain ⟨_,⟨z,path,seen,result,rfl⟩,paid,steps⟩ := run guard body finish
  exact ⟨z,path,seen,result,paid,steps⟩

/-- The sole meeting point of the passes. Both must work for arbitrary
    admissible primitive witnesses before this driver can be used. -/
theorem combine (laws : D.Laws γ site) (prices : Costs D) (resources : Resources D γ) :
    Run D γ site := by
  constructor
  intro start k vs init phase
  obtain ⟨z,path,seen,result,paid,steps⟩ := prices.execute (vs := vs) (operations laws) init phase
  have guard := laws.guard z seen.toLive
  rw [show (D.turn z).flag = false from seen.checked.1] at guard
  have endAt := resources.restore seen
  exact ⟨_,⟨⟨seen,guard,prices.terminal seen,endAt.old,endAt.retire,endAt.frame⟩,
    resources.history path,result⟩,paid,steps⟩

theorem separate (laws : D.Laws γ site) : Run D γ site :=
  combine laws (inferCosts D) (inferResources (localFacts laws))

/-- The same loop-only VC, with the caller's cleanup obligation. -/
theorem Run.traversal (run : Run D γ site) (init : D.Live start)
    (phase : Object.Ordinary k) {post cleanup : β → Memory → Prop}
    (finish : ∀ z, D.Finished γ site start z (D.answer start) →
      post (D.answer start) (D.tested z) ∧ cleanup (D.answer start) (D.tested z)) :
    Traversal p site.pos.statement (D.store start) k vs (D.answer start) (D.slots start)
      post cleanup := by
  obtain ⟨z,ended,paid,path⟩ := run.atTest (vs := vs) init phase
  obtain ⟨result,released⟩ := finish z ended
  rw [site.anchor]
  exact ⟨_,result,released,paid,Nat.le_trans (Nat.le_of_eq paid) init.room,To.step rfl rfl path⟩

/-- Project an independently produced segment to the original indexed
    operation. The shared final cleanup lemma reads this segment's own
    history and payment. There is no call to the joint traversal. -/
theorem Run.rule (run : Run D γ site) (laws : D.Laws γ site) (init : D.Live start)
    {code tail : Code} {args stack : Stack} {entryWord returnWord : Word} {exit : β → Exit}
    (phase : Object.Ordinary tail)
    (enter : Segment p (.live code args (D.publicStore start))
      (.live (loopTest site.test site.body .skip ++ tail) stack (D.store start)) entryWord)
    (leave : ∀ z, D.Finished γ site start z (D.answer start) →
      Segment p (.live tail stack (D.tested z))
        (resume k vs (exit (D.answer z)) (D.returned z)) returnWord) :
    Rule γ p (.live code args (D.publicStore start)) (D.publicStore start) (D.owns start) k vs
      (fun e out w => iprop(∃ z, ⌜D.Cleanup start z ∧ e = exit (D.answer start) ∧
        out = D.returned z ∧ w = entryWord ++ returnWord⌝ ∗ D.owns z)) := by
  obtain ⟨z,ended,paid,path⟩ := run.atTest (vs := stack) init phase
  have last := leave z ended
  rw [ended.result] at last
  refine Rule.lift (out := D.returned z) (exit := exit (D.answer start))
    (word := entryWord ++ returnWord) (enter.trans (path.trans last)) ?_
  iintro H
  imod ended.history.update $$ H with H
  ihave ⟨W,R⟩ := ended.stop.frame $$ H
  imodintro
  iframe W
  iapply exists_intro z
  iframe R
  ipureintro
  exact ⟨laws.cleanup init ended paid,rfl,rfl,rfl⟩

end Theseus.Framework.SeparateLoop

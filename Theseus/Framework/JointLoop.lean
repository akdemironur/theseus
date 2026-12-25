import Theseus.Framework.WhileVC
import Theseus.Library.Padding
import Theseus.Logic.Changes

/-! Shrinking traversals with private temporaries. The suffix determines
    the structural recursion. One proved local decision fixes the branch,
    both charges, the next cursor and the two actual machine endpoints.
    An empty suffix must stop. A nonempty suffix may also stop. -/
noncomputable section
namespace Theseus.Framework.JointLoop
open VC Library Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

/-- The loop and code used by the proof must belong to the selected definition. -/
structure Site (p : Program) where
  source : Definition p
  pos : LoopSite source
  test : Expr
  body : Stmt
  anchor : pos.statement = .loop test body .skip true

inductive Decision (σ : Type) where
  | stop (guardSlots : Nat)
  | advance (guardSlots bodySlots : Nat) (next : σ)

def Decision.fee {σ : Type} : Decision σ → Nat
  | .stop g | .advance g _ _ => g

def Decision.flag {σ : Type} : Decision σ → Bool
  | .stop _ => false
  | .advance .. => true

structure Cursor (σ α : Type) where
  state : σ
  rest : List α
  paid : Nat

/-- The public store and the private activation have one common old
    prefix. Cells in this prefix may change on an advance. Both stores
    have constant extent before padding, including on a deletion. -/
structure Model (σ α β : Type) where
  empty : σ → Nat
  decide : σ → α → List α → Decision σ
  value : σ → List α → β
  inv : Cursor σ α → Prop
  ready : σ → List α → Prop
  own : σ → List α → Assertion
  writes : Nat → Prop
  retires : α → Nat → Prop
  base : σ → Memory
  activation : σ → Memory
  extent : Nat
  width : Nat
  baseSize : ∀ q, (base q).blocks.size = extent
  localSize : ∀ q, (activation q).blocks.size = extent + width
  prior : ∀ q j, j < extent → (activation q).blocks[j]? = (base q).blocks[j]?

namespace Model

variable {σ α β : Type} (D : Model σ α β)
  {z start t : Cursor σ α} {u v w : Memory} {γ : GName}
  {p : Program} {site : Site p} {k : Code} {vs : Stack}

def turn (z : Cursor σ α) : Decision σ :=
  match z.rest with
  | [] => .stop (D.empty z.state)
  | x::xs => D.decide z.state x xs

/-- Computed on the input, independent of any observed run or post-store. -/
def cost : σ → List α → Nat
  | q, [] => D.empty q
  | q, x::xs =>
    match D.decide q x xs with
    | .stop g => g
    | .advance g b r => g + b + cost r xs

def slots (z : Cursor σ α) := D.cost z.state z.rest
def answer (z : Cursor σ α) := D.value z.state z.rest
def publicStore (z : Cursor σ α) := D.base z.state
def owns (z : Cursor σ α) := D.own z.state z.rest
def store (z : Cursor σ α) := Method.padded (D.activation z.state) z.paid
def tested (z : Cursor σ α) := Method.padded (D.store z) (D.turn z).fee
def finalCount (z : Cursor σ α) := D.width + (z.paid + (D.turn z).fee)
def returned (z : Cursor σ α) := Method.padded (D.publicStore z) (D.finalCount z)

/-- An advance uses precisely the head chosen by the decision, including
    its post-guard count. The tail cannot be replaced by an equal-length list. -/
inductive Move (D : Model σ α β) : Cursor σ α → Cursor σ α → Prop where
  | step {q r : σ} {x : α} {xs : List α} {j g b : Nat}
      (selected : D.decide q x xs = .advance g b r) :
      Move D ⟨q,x::xs,j⟩ ⟨r,xs,j+g+b⟩

def plan : Plan (Cursor σ α) β where
  valid a m := D.inv a ∧ m = D.store a
  footprint a _ := D.ready a.state a.rest
  rank a := a.rest.length
  slots := D.slots
  value := D.answer
  tested a _ flag m := (D.turn a).flag = flag ∧ m = D.tested a
  move a _ _ b m := D.Move a b ∧ m = D.store b

abbrev Live (z : Cursor σ α) := D.plan.Live z (D.store z)

theorem storeSize (z : Cursor σ α) : (D.store z).blocks.size = D.extent + D.width + z.paid := by
  rw [store,Method.padded_size,D.localSize]

theorem priorStore (z : Cursor σ α) {j : Nat} (lt : j < D.extent) :
    (D.store z).blocks[j]? = (D.publicStore z).blocks[j]? :=
  (Object.holes_at (by rw [D.localSize]; omega : j < (D.activation z.state).blocks.size)
    z.paid).trans (D.prior z.state j lt)

theorem priorTest (z : Cursor σ α) {j : Nat} (lt : j < D.extent) :
    (D.tested z).blocks[j]? = (D.publicStore z).blocks[j]? :=
  (Object.holes_at (by rw [D.storeSize]; omega : j < (D.store z).blocks.size)
    (D.turn z).fee).trans (D.priorStore z lt)

theorem enabled (yes : (D.turn z).flag = true) : ∃ t, D.Move z t := by
  rcases z with ⟨q,xs,j⟩
  rcases xs with _|⟨x,xs⟩
  · cases yes
  · change (D.decide q x xs).flag = true at yes
    cases selected : D.decide q x xs with
    | stop => rw [selected] at yes; cases yes
    | advance => exact ⟨_,.step selected⟩

theorem chargeStop (no : (D.turn z).flag = false) :
    D.slots z = (D.turn z).fee := by
  rcases z with ⟨q,xs,j⟩
  rcases xs with _|⟨x,xs⟩
  · rfl
  · change (D.decide q x xs).flag = false at no
    simp only [slots,cost,turn]
    cases selected : D.decide q x xs with
    | stop => rfl
    | advance => rw [selected] at no; cases no

theorem chargeMove (move : D.Move z t) :
    t.paid + D.slots t = z.paid + D.slots z := by
  cases move with
  | step selected => simp only [slots,cost,selected,Nat.add_assoc]

/-- Local representation laws. Dropping the head retires only those
    addresses promised by the representation. The survivor test compares
    full blocks, so a change in generation or phase is visible. -/
structure Change (γ : GName) (z t : Cursor σ α) : Prop where
  scopes : (D.publicStore t).scopes = (D.publicStore z).scopes
  update : heap γ (D.publicStore z) ∗ D.owns z ⊢ |==>
    (heap γ (D.publicStore t) ∗ D.owns t)
  gone : ∀ x, z.rest = x::t.rest → ∀ j, D.retires x j →
    (D.publicStore t).blocks[j]? = some none
  staysDead : ∀ j : Nat, (D.publicStore z).blocks[j]? = some none →
    (D.publicStore t).blocks[j]? = some none
  kept : ∀ x ∈ t.rest, ∀ j, D.retires x j →
    (D.publicStore t).blocks[j]? = (D.publicStore z).blocks[j]?
  outside : ∀ j, ¬D.writes j →
    (D.publicStore t).blocks[j]? = (D.publicStore z).blocks[j]?

/-- These are local guard and body obligations. Neither recursive slot
    equations nor a traversal-wide heap transfer are inputs. -/
structure Laws (γ : GName) (site : Site p) : Prop where
  runtime : ∀ z, D.Live z → (D.publicStore z).constantFloor = none
  present : ∀ z, D.Live z → ∀ x ∈ z.rest, ∀ j, D.retires x j →
    ∃ b, (D.publicStore z).blocks[j]? = some (some b)
  guard : ∀ z, D.Live z →
    OrdinaryEval p site.test (D.store z) (boolean (D.turn z).flag) (D.tested z)
  body : ∀ z t, D.Live z → D.Move z t → CheckedExec p site.body (D.tested z) (D.store t)
  inv : ∀ z t, D.Live z → D.Move z t → D.inv t
  support : ∀ z t, D.Live z → D.Move z t → D.ready t.state t.rest
  answer : ∀ z t, D.Live z → D.Move z t → D.answer t = D.answer z
  change : ∀ z t, D.Live z → D.Move z t → D.Change γ z t

/-- Both projections retain the entire transition as indices. A numerical
    equality alone cannot be paired with ownership of a different step. -/
structure Charge (z : Cursor σ α) (u v : Memory) (t : Cursor σ α) (w : Memory) : Prop where
  seen : D.plan.Advanced z u v t w
  balance : w.blocks.size + D.slots t = u.blocks.size + D.slots z

structure Ownership (γ : GName) (z : Cursor σ α) (u v : Memory)
    (t : Cursor σ α) (w : Memory) : Prop where
  seen : D.plan.Advanced z u v t w
  change : D.Change γ z t
  old : ∀ j, j < D.extent → v.blocks[j]? = (D.publicStore z).blocks[j]?
  new : ∀ j, j < D.extent → w.blocks[j]? = (D.publicStore t).blocks[j]?

structure Joint (γ : GName) (site : Site p) (z : Cursor σ α) (u v : Memory)
    (t : Cursor σ α) (w : Memory) : Prop where
  charge : D.Charge z u v t w
  ownership : D.Ownership γ z u v t w
  guard : OrdinaryEval p site.test u (boolean true) v
  body : CheckedExec p site.body v w
  remaining : D.plan.Live t w
  descent : t.rest.length < z.rest.length
  stable : D.answer t = D.answer z

structure Stop (γ : GName) (site : Site p) (z : Cursor σ α) (u v : Memory) : Prop where
  seen : D.plan.Seen z u false v
  guard : OrdinaryEval p site.test u (boolean false) v
  paid : v.blocks.size = u.blocks.size + D.slots z
  old : ∀ j, j < D.extent → v.blocks[j]? = (D.publicStore z).blocks[j]?
  retire : ∀ j, u.blocks.size ≤ j → j < v.blocks.size → v.blocks[j]? = some none
  frame : heap γ (D.publicStore z) ∗ D.owns z ⊢ heap γ (D.returned z) ∗ D.owns z

variable {D}

theorem Laws.advance (laws : D.Laws γ site) (edge : D.plan.Advanced z u v t w) :
    D.Joint γ site z u v t w := by
  obtain ⟨hu,hv,move,hw⟩ : u = D.store z ∧ v = D.tested z ∧ D.Move z t ∧ w = D.store t :=
    ⟨edge.holds.2,edge.checked.2,edge.change⟩
  subst u v w
  have live : D.Live z := edge.toSeen.toLive
  have test := laws.guard z live
  rw [show (D.turn z).flag = true from edge.checked.1] at test
  have paid : (D.store t).blocks.size + D.slots t = (D.store z).blocks.size + D.slots z := by
    have sum := D.chargeMove move
    rw [D.storeSize,D.storeSize]
    omega
  have ready : D.plan.Live t (D.store t) :=
    ⟨⟨laws.inv z t live move,rfl⟩,laws.support z t live move,
      Nat.le_trans (Nat.le_of_eq paid) edge.room⟩
  exact ⟨⟨edge,paid⟩,⟨edge,laws.change z t live move,fun _ => D.priorTest z,
    fun _ => D.priorStore t⟩,test,laws.body z t live move,ready,
    by cases move; exact Nat.lt_succ_self _,laws.answer z t live move⟩

theorem Laws.continueFrom (laws : D.Laws γ site) (seen : D.plan.Seen z u true v) :
    ∃ t w, D.Joint γ site z u v t w := by
  obtain ⟨t,move⟩ := D.enabled seen.checked.1
  have edge : D.plan.Advanced z u v t (D.store t) := ⟨seen,move,rfl⟩
  exact ⟨_,_,laws.advance edge⟩

theorem Laws.stop (laws : D.Laws γ site) (seen : D.plan.Seen z u false v) :
    D.Stop γ site z u v := by
  have hu : u = D.store z := seen.holds.2
  have hv : v = D.tested z := seen.checked.2
  subst u v
  have live : D.Live z := seen.toLive
  have test := laws.guard z live
  have no : (D.turn z).flag = false := seen.checked.1
  rw [no] at test
  have shift := Changes.holes (D.store z) (D.turn z).fee D.writes
  refine ⟨seen,test,?_,fun _ => D.priorTest z,shift.retired,?_⟩
  · rw [D.chargeStop no]
    exact shift.size
  apply sep_mono_left
  apply heap.transport (out := D.returned z) _ (laws.runtime z live)
  intro j b old
  exact (Object.holes_at (Array.getElem?_eq_some_iff.mp old).choose (D.finalCount z)).trans old

/-- The prefix records identities, not just a counter. The heap update
    is attached to the same cursor with which the next guard starts. -/
structure Prefix (D : Model σ α β) (γ : GName) (start z : Cursor σ α) : Prop where
  scopes : (D.publicStore z).scopes = (D.publicStore start).scopes
  dead : ∀ j : Nat, (D.publicStore start).blocks[j]? = some none →
    (D.publicStore z).blocks[j]? = some none
  split : ∃ gone, start.rest = gone ++ z.rest ∧
    ∀ x ∈ gone, ∀ j, D.retires x j → (D.publicStore z).blocks[j]? = some none
  kept : ∀ x ∈ z.rest, ∀ j, D.retires x j →
    (D.publicStore z).blocks[j]? = (D.publicStore start).blocks[j]?
  outside : ∀ j, ¬D.writes j →
    (D.publicStore z).blocks[j]? = (D.publicStore start).blocks[j]?
  update : heap γ (D.publicStore start) ∗ D.owns start ⊢ |==>
    (heap γ (D.publicStore z) ∗ D.owns z)

theorem Prefix.initial : D.Prefix γ start start := by
  refine ⟨rfl,fun _ h => h,⟨[],rfl,by simp⟩,fun _ _ _ _ => rfl,fun _ _ => rfl,?_⟩
  iintro H
  imodintro
  iexact H

theorem Prefix.extend (history : D.Prefix γ start z)
    (edge : D.Ownership γ z u v t w) : D.Prefix γ start t := by
  have change := edge.change
  obtain ⟨x,tail⟩ : ∃ x, z.rest = x::t.rest := by
    have mv : D.Move z t := edge.seen.change.1
    cases mv
    exact ⟨_,rfl⟩
  obtain ⟨gone,eq,retired⟩ := history.split
  refine ⟨change.scopes.trans history.scopes,fun j h => change.staysDead j (history.dead j h),
    ⟨gone ++ [x],by simp only [eq,tail,List.append_assoc,List.singleton_append],?_⟩,?_,
    fun j away => (change.outside j away).trans (history.outside j away),?_⟩
  · intro y hy j covered
    rcases List.mem_append.mp hy with old | here
    · exact change.staysDead j (retired y old j covered)
    · obtain rfl := List.mem_singleton.mp here
      exact change.gone _ tail j covered
  · intro y hy j covered
    exact (change.kept y hy j covered).trans (history.kept y (by rw [tail]; exact .tail _ hy) j covered)
  · iintro H
    imod history.update $$ H with H
    iapply change.update $$ H

theorem Prefix.advance (history : D.Prefix γ start z)
    (joint : D.Joint γ site z u v t w) : D.Prefix γ start t :=
  history.extend joint.ownership

structure Finished (D : Model σ α β) (γ : GName) (site : Site p)
    (start z : Cursor σ α) (answer : β) : Prop where
  stop : D.Stop γ site z (D.store z) (D.tested z)
  history : D.Prefix γ start z
  result : D.answer z = answer

/-- Strengthen the invariant of the existing all-orders rule with an
    accumulated update. The update is obtained inside the *same* derivation
    that supplies the endpoint and the exact charge. -/
theorem Laws.track (laws : D.Laws γ site) (init : D.Live start)
    (phase : Object.Ordinary k) (I : Cursor σ α → Prop) (first : I start)
    (next : ∀ {a b}, I a → D.Live a → D.Move a b → I b) :
    ∃ z, D.Finished γ site start z (D.answer start) ∧ I z ∧
      (D.tested z).blocks.size = (D.store start).blocks.size + D.slots start ∧
      To p (.live (loopTest site.test site.body .skip ++ k) vs (D.store start))
        (.live k vs (D.tested z)) := by
  let valid := fun z m => D.plan.Live z m ∧ D.Prefix γ start z ∧ I z
  let done := fun answer v => ∃ z, D.Finished γ site start z answer ∧ I z ∧ v = D.tested z
  have initial : valid start (D.store start) := ⟨init,Prefix.initial,first⟩
  have run := While.account (p := p) (test := site.test) (body := site.body) (vs := vs)
    valid (fun z => z.rest.length) D.slots D.answer D.plan.tested done phase initial
  have guard : ∀ a u, valid a u →
      ∃ b v, D.plan.tested a u b v ∧ OrdinaryEval p site.test u (boolean b) v := by
    rintro a u ⟨live,_⟩
    have eq : u = D.store a := live.holds.2
    subst u
    exact ⟨_,_,⟨rfl,rfl⟩,laws.guard a live⟩
  have body : ∀ a u v, valid a u → D.plan.tested a u true v →
      ∃ b w, CheckedExec p site.body v w ∧ valid b w ∧ b.rest.length < a.rest.length ∧
        D.answer b = D.answer a ∧ w.blocks.size + D.slots b = u.blocks.size + D.slots a := by
    rintro a u v ⟨live,history,extra⟩ test
    have hu : u = D.store a := live.holds.2
    subst u
    have seen : D.plan.Seen a (D.store a) true v := ⟨live,test⟩
    obtain ⟨b,w,joint⟩ := laws.continueFrom seen
    exact ⟨b,w,joint.body,⟨joint.remaining,history.advance joint,
      next extra seen.toLive joint.charge.seen.change.1⟩,
      joint.descent,joint.stable,joint.charge.balance⟩
  have finish : ∀ a u v, valid a u → D.plan.tested a u false v →
      done (D.answer a) v ∧ v.blocks.size = u.blocks.size + D.slots a := by
    rintro a u v ⟨live,history,extra⟩ test
    have hu : u = D.store a := live.holds.2
    have hv : v = D.tested a := test.2
    subst u v
    have seen : D.plan.Seen a (D.store a) false (D.tested a) := ⟨live,test⟩
    have stop := laws.stop seen
    exact ⟨⟨a,⟨stop,history,rfl⟩,extra,rfl⟩,stop.paid⟩
  obtain ⟨_,⟨z,endAt,extra,rfl⟩,paid,path⟩ := run guard body finish
  exact ⟨z,endAt,extra,paid,path⟩

theorem Laws.atTest (laws : D.Laws γ site) (init : D.Live start)
    (phase : Object.Ordinary k) :
    ∃ z, D.Finished γ site start z (D.answer start) ∧
      (D.tested z).blocks.size = (D.store start).blocks.size + D.slots start ∧
      To p (.live (loopTest site.test site.body .skip ++ k) vs (D.store start))
        (.live k vs (D.tested z)) := by
  obtain ⟨z,ended,_,paid,path⟩ := laws.track (vs := vs) init phase (fun _ => True) trivial
    (fun _ _ _ => trivial)
  exact ⟨z,ended,paid,path⟩

/-- Projection to the original public traversal judgment. Here the caller
    can retain a representation-specific release obligation on the shell. -/
theorem Laws.traversal (laws : D.Laws γ site) (init : D.Live start)
    (phase : Object.Ordinary k) {post cleanup : β → Memory → Prop}
    (finish : ∀ z, D.Finished γ site start z (D.answer start) →
      post (D.answer start) (D.tested z) ∧ cleanup (D.answer start) (D.tested z)) :
    Traversal p site.pos.statement (D.store start) k vs (D.answer start) (D.slots start)
      post cleanup := by
  obtain ⟨z,ended,paid,path⟩ := laws.atTest (vs := vs) init phase
  obtain ⟨result,released⟩ := finish z ended
  rw [site.anchor]
  refine ⟨_,result,released,paid,Nat.le_trans (Nat.le_of_eq paid) init.room,?_⟩
  exact To.step rfl rfl path

/-- Conditions on the actual public endpoint. Besides the old footprint
    and the exact paid amount, retain each consumed identity and the
    *original block* of each survivor, including generation and phase. -/
structure Cleanup (D : Model σ α β) (start z : Cursor σ α) : Prop where
  result : D.answer z = D.answer start
  stopped : (D.turn z).flag = false
  ready : D.ready z.state z.rest
  count : D.finalCount z = D.width + (start.paid + D.slots start)
  total : (D.returned z).blocks.size = (D.publicStore start).blocks.size + D.finalCount z
  bound : (D.returned z).blocks.size ≤ 2^31
  scopes : (D.returned z).scopes = (D.publicStore start).scopes
  locals : ∀ j, D.extent ≤ j → j < (D.returned z).blocks.size →
    (D.returned z).blocks[j]? = some none
  dead : ∀ j : Nat, (D.publicStore start).blocks[j]? = some none →
    (D.returned z).blocks[j]? = some none
  split : ∃ gone, start.rest = gone ++ z.rest ∧
    ∀ x ∈ gone, ∀ j, D.retires x j → (D.returned z).blocks[j]? = some none
  kept : ∀ x ∈ z.rest, ∀ j, D.retires x j →
    (D.returned z).blocks[j]? = (D.publicStore start).blocks[j]?
  outside : ∀ j, j < D.extent → ¬D.writes j →
    (D.returned z).blocks[j]? = (D.publicStore start).blocks[j]?

theorem Laws.cleanup (laws : D.Laws γ site) (init : D.Live start)
    (ended : D.Finished γ site start z (D.answer start))
    (paid : (D.tested z).blocks.size = (D.store start).blocks.size + D.slots start) :
    D.Cleanup start z := by
  have history := ended.history
  have base : (D.publicStore z).blocks.size = D.extent := D.baseSize _
  have old : (D.publicStore start).blocks.size = D.extent := D.baseSize _
  have pad := Changes.holes (D.publicStore z) (D.finalCount z) D.writes
  have finalSize : (D.returned z).blocks.size = D.extent + D.finalCount z := by
    rw [returned,Method.padded_size,base]
  have size : (D.tested z).blocks.size = D.extent + D.finalCount z := by
    rw [tested,Method.padded_size,D.storeSize,finalCount]
    omega
  have count : D.finalCount z = D.width + (start.paid + D.slots start) := by
    rw [size,D.storeSize] at paid
    omega
  have room : (D.store start).blocks.size + D.slots start ≤ 2^31 := init.room
  refine ⟨ended.result,ended.stop.seen.checked.1,ended.stop.seen.owns,count,
    by rw [finalSize,old],by rw [finalSize,←size,paid]; exact room,history.scopes,?_,
    fun j was => pad.dead j (history.dead j was),?_,?_,?_⟩
  · intro j lo hi
    exact pad.retired j (by rw [base]; exact lo) hi
  · obtain ⟨gone,eq,released⟩ := history.split
    exact ⟨gone,eq,fun x hx j own => pad.dead j (released x hx j own)⟩
  · intro x hx j own
    obtain ⟨_,present⟩ := laws.present z ended.stop.seen.toLive x hx j own
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp present).choose
      (D.finalCount z)).trans (history.kept x hx j own)
  · intro j lt away
    exact (Object.holes_at (by rw [base]; exact lt : j < (D.publicStore z).blocks.size)
      (D.finalCount z)).trans (history.outside j away)

/-- Transfer the same endpoint and its resources to the caller. Each
    traversal supplies its own evidence for the pure postcondition. -/
theorem Finished.lift (ended : D.Finished γ site start z (D.answer start))
    {code tail : Code} {args stack : Stack} {entryWord returnWord : Word} {exit : β → Exit}
    {post : Cursor σ α → Exit → Memory → Word → Prop}
    (enter : Segment p (.live code args (D.publicStore start))
      (.live (loopTest site.test site.body .skip ++ tail) stack (D.store start)) entryWord)
    (path : To p (.live (loopTest site.test site.body .skip ++ tail) stack (D.store start))
      (.live tail stack (D.tested z)))
    (leave : Segment p (.live tail stack (D.tested z))
      (resume k vs (exit (D.answer z)) (D.returned z)) returnWord)
    (result : post z (exit (D.answer start)) (D.returned z) (entryWord ++ returnWord)) :
    Rule γ p (.live code args (D.publicStore start)) (D.publicStore start) (D.owns start) k vs
      (fun e out w => iprop(∃ t, ⌜post t e out w⌝ ∗ D.owns t)) := by
  rw [ended.result] at leave
  refine Rule.lift (out := D.returned z) (exit := exit (D.answer start))
    (word := entryWord ++ returnWord) (enter.trans (path.trans leave)) ?_
  iintro H
  imod ended.history.update $$ H with H
  ihave ⟨W,R⟩ := ended.stop.frame $$ H
  imodintro
  iframe W
  iapply exists_intro z
  iframe R
  ipureintro
  exact result

/-- The adapter still owes the concrete entry and return paths. It cannot
    replace either one by a statement about a memory size. -/
theorem Laws.rule (laws : D.Laws γ site) (init : D.Live start)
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
  obtain ⟨z,ended,paid,path⟩ := laws.atTest (vs := stack) init phase
  refine ended.lift (exit := exit) enter path (leave z ended) ?_
  exact ⟨laws.cleanup init ended paid,rfl,rfl,rfl⟩

end Model
end Theseus.Framework.JointLoop

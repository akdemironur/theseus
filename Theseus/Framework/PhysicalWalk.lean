import Theseus.Framework.Physical

/-! Compute a finite edit list before entering the selected loop.
    A single While.account proof threads both the public transfer and
    the exact relation from the initial activation to the last test.
    Only the actual move permits prepending the chosen edits. -/
noncomputable section
namespace Theseus.Framework.Physical
open VC Library Logic Logic.Indexed JointLoop Iris Iris.BI
local bi (IProp CppGF)

variable {σ α β : Type} {p : Program} {site : Site p} {γ : GName}
  {T : Table σ α} {D : Model σ α β} {start z t : Cursor σ α} {k : Code} {vs : Stack}

namespace Table

def script (T : Table σ α) : σ → List α → Option (List Atom)
  | q, [] => match T.turn q [] with
    | some (.stop _) => some (T.guard ⟨q,[],0⟩)
    | _ => none
  | q, x::xs =>
    let z : Cursor σ α := ⟨q,x::xs,0⟩
    match T.turn q (x::xs) with
    | some (.stop _) => some (T.guard z)
    | some (.advance _ _ r) => (T.script r xs).map ((T.guard z ++ T.body z) ++ ·)
    | none => none

theorem Matches.last (ok : T.Matches D) (no : (D.turn z).flag = false) :
    T.script z.state z.rest = some (T.guard z) := by
  rcases z with ⟨q,_|⟨x,xs⟩,j⟩
  · change T.script q [] = _
    rw [script,ok]
    rfl
  · change T.script q (x::xs) = _
    change (D.decide q x xs).flag = false at no
    rw [script,ok]
    simp only [Model.turn]
    cases dec : D.decide q x xs with
    | stop => rfl
    | advance => rw [dec] at no; cases no

theorem Matches.next (ok : T.Matches D) (step : D.Move z t) :
    T.script z.state z.rest =
      (T.script t.state t.rest).map ((T.guard z ++ T.body z) ++ ·) := by
  cases step with
  | @step q r x xs j g b chosen =>
    change T.script q (x::xs) = _
    rw [script,ok]
    simp only [Model.turn,chosen]
    rfl

/-- Project a fact from the script using just the selected row and the
    projection for its actual successor. A stop still contributes its test. -/
theorem Matches.fold (ok : T.Matches D) (P : Cursor σ α → List Atom → Prop)
    (last : ∀ z, (D.turn z).flag = false → P z (T.guard z))
    (step : ∀ z t xs, D.Move z t → P t xs → P z ((T.guard z ++ T.body z) ++ xs))
    {xs : List Atom} (plan : T.script z.state z.rest = some xs) : P z xs := by
  induction h : z.rest.length using Nat.strongRecOn generalizing z xs with
  | ind n ih =>
    cases test : (D.turn z).flag with
    | false =>
      rw [ok.last test] at plan
      cases Option.some.inj plan
      exact last z test
    | true =>
      obtain ⟨t,move⟩ := D.enabled test
      rw [ok.next move] at plan
      cases dec : T.script t.state t.rest with
      | none => rw [dec] at plan; cases plan
      | some ys =>
        rw [dec] at plan
        cases Option.some.inj plan
        have lt : t.rest.length < z.rest.length := by cases move; simp
        exact step _ _ _ move (ih _ (show t.rest.length < n by omega) dec rfl)

end Table

/-- Store the consumed part as a proof which can prepend it to any
    checked suffix. No post-state or future value is an input. -/
def Accumulated (T : Table σ α) (D : Model σ α β) (start z : Cursor σ α) :=
  ∀ {out tail}, T.script z.state z.rest = some tail → Edits (D.store z) out tail →
    ∃ xs, T.script start.state start.rest = some xs ∧ Edits (D.store start) out xs

theorem Accumulated.extend (initial : Accumulated T D start z)
    (check : Checked T D γ site) (live : D.Live z) (move : D.Move z t) :
    Accumulated T D start t := by
  intro out tail schedule rest
  have first := (check.guard _ live).thenDo (check.body _ _ live move)
  apply initial _ (first.thenDo rest)
  rw [check.matchesPlan.next move,schedule]
  rfl

/-- The inferred summary refers to the actual initial and terminal
    activations, before retirement of the loop's outer shell. -/
structure Summary (T : Table σ α) (D : Model σ α β) (start z : Cursor σ α)
    (xs : List Atom) : Prop where
  plan : T.script start.state start.rest = some xs
  cost : T.cost start.state start.rest = some (spent xs)
  edits : Edits (D.store start) (D.tested z) xs
  exactCost : spent xs = D.slots start

theorem Summary.protect {xs : List Atom} (s : Summary T D start z xs)
    {projections : List Projection} {pr : Projection} (kept : pr ∈ keep xs projections) :
    pr.Kept (D.store start) (D.tested z) :=
  s.edits.frame.kept kept

/-- A projected frame survives both entry and retirement of the activation. -/
theorem Summary.outside {xs : List Atom} (s : Summary T D start z xs)
    {j : Nat} (old : j < D.extent) (away : j ∉ affected xs) :
    (D.returned z).blocks[j]? = (D.publicStore start).blocks[j]? := by
  have kept : Projection.block j ∈ keep xs [.block j] := by
    simp [keep,Projection.blocked,away]
  have preserved : (D.tested z).blocks[j]? = (D.store start).blocks[j]? :=
    s.protect kept (by rw [D.storeSize]; omega)
  have bound : j < (D.publicStore z).blocks.size := by
    rw [Model.publicStore,D.baseSize]
    exact old
  exact (Object.holes_at bound (D.finalCount z)).trans
    ((D.priorTest z old).symm.trans (preserved.trans (D.priorStore start old)))

theorem Checked.walk (check : Checked T D γ site) (init : D.Live start)
    (phase : Object.Ordinary k) :
    ∃ z xs, D.Finished γ site start z (D.answer start) ∧
      Summary T D start z xs ∧ D.Cleanup start z ∧
      To p (.live (loopTest site.test site.body .skip ++ k) vs (D.store start))
        (.live k vs (D.tested z)) := by
  let valid := fun z m => D.plan.Live z m ∧ D.Prefix γ start z ∧ Accumulated T D start z
  let done := fun answer v => ∃ z xs, D.Finished γ site start z answer ∧
    v = D.tested z ∧ T.script start.state start.rest = some xs ∧ Edits (D.store start) v xs
  have initial : valid start (D.store start) :=
    ⟨init,Model.Prefix.initial,fun ok relation => ⟨_,ok,relation⟩⟩
  have run := While.account (p := p) (test := site.test) (body := site.body) (vs := vs)
    valid (fun z => z.rest.length) D.slots D.answer D.plan.tested done phase initial
  have guard : ∀ a u, valid a u →
      ∃ b v, D.plan.tested a u b v ∧ OrdinaryEval p site.test u (boolean b) v := by
    rintro a u ⟨live,_⟩
    have eq : u = D.store a := live.holds.2
    subst u
    exact ⟨_,_,⟨rfl,rfl⟩,check.laws.guard a live⟩
  have body : ∀ a u v, valid a u → D.plan.tested a u true v →
      ∃ b w, CheckedExec p site.body v w ∧ valid b w ∧ b.rest.length < a.rest.length ∧
        D.answer b = D.answer a ∧ w.blocks.size + D.slots b = u.blocks.size + D.slots a := by
    rintro a u v ⟨live,history,earlier⟩ test
    have eq : u = D.store a := live.holds.2
    subst u
    have seen : D.plan.Seen a (D.store a) true v := ⟨live,test⟩
    obtain ⟨b,w,joint⟩ := check.laws.continueFrom seen
    have after : Accumulated T D start b := earlier.extend check seen.toLive joint.charge.seen.change.1
    exact ⟨b,w,joint.body,⟨joint.remaining,history.advance joint,after⟩,
      joint.descent,joint.stable,joint.charge.balance⟩
  have finish : ∀ a u v, valid a u → D.plan.tested a u false v →
      done (D.answer a) v ∧ v.blocks.size = u.blocks.size + D.slots a := by
    rintro a u v ⟨live,history,earlier⟩ test
    have hu : u = D.store a := live.holds.2
    have hv : v = D.tested a := test.2
    subst u v
    have stop := check.laws.stop (z := a) ⟨live,test⟩
    obtain ⟨xs,plan,edits⟩ := earlier (check.matchesPlan.last test.1) (check.guard a live)
    exact ⟨⟨a,xs,⟨stop,history,rfl⟩,rfl,plan,edits⟩,stop.paid⟩
  obtain ⟨_,⟨z,xs,ended,rfl,plan,edits⟩,paid,path⟩ := run guard body finish
  have charge : spent xs = D.slots start := Nat.add_left_cancel (edits.frame.size.symm.trans paid)
  exact ⟨z,xs,ended,⟨plan,by rw [charge,check.matchesPlan.cost]; rfl,edits,charge⟩,
    check.laws.cleanup init ended paid,path⟩

/-- The caller may use both the inferred writes and the physical end
    of the traversal. The exit still has to be proved from the real
    instructions and consumes the resources of the selected endpoint. -/
theorem Checked.rule (check : Checked T D γ site) (init : D.Live start)
    {code tail : Code} {args stack : Stack} {entryWord returnWord : Word} {exit : β → Exit}
    (phase : Object.Ordinary tail)
    (enter : Segment p (.live code args (D.publicStore start))
      (.live (loopTest site.test site.body .skip ++ tail) stack (D.store start)) entryWord)
    (leave : ∀ z, D.Finished γ site start z (D.answer start) →
      Segment p (.live tail stack (D.tested z))
        (resume k vs (exit (D.answer z)) (D.returned z)) returnWord) :
    Rule γ p (.live code args (D.publicStore start)) (D.publicStore start) (D.owns start) k vs
      (fun e out w => iprop(∃ z, ⌜D.Cleanup start z ∧ (∃ xs, Summary T D start z xs) ∧
        e = exit (D.answer start) ∧ out = D.returned z ∧ w = entryWord ++ returnWord⌝ ∗
        D.owns z)) := by
  obtain ⟨z,xs,ended,summary,cleanup,path⟩ := check.walk (vs := stack) init phase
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
  exact ⟨cleanup,⟨xs,summary⟩,rfl,rfl,rfl⟩

end Theseus.Framework.Physical

/-! Charge the two local evaluations from one live cursor.
    These equations inspect the selected decision and its actual successor.
    No closed formula for the cost of a suffix is needed. -/
namespace Theseus.Framework.JointLoop.Model
open Library

variable {σ α β : Type} (D : Model σ α β) {z t : Cursor σ α}

/-- The body contributes no slots on either kind of stop. -/
def bodyFee (z : Cursor σ α) : Nat :=
  match D.turn z with
  | .stop _ => 0
  | .advance _ b _ => b

theorem movePaid (move : D.Move z t) :
    t.paid = z.paid + (D.turn z).fee + D.bodyFee z := by
  cases move with
  | step selected => simp only [turn,bodyFee,selected,Decision.fee]

theorem moveSlots (move : D.Move z t) :
    D.slots z = (D.turn z).fee + D.bodyFee z + D.slots t := by
  have sum := D.chargeMove move
  rw [D.movePaid move] at sum
  omega

theorem guardSlots (z : Cursor σ α) : (D.turn z).fee ≤ D.slots z := by
  cases test : (D.turn z).flag with
  | false => exact Nat.le_of_eq (D.chargeStop test).symm
  | true =>
    obtain ⟨t,move⟩ := D.enabled test
    rw [D.moveSlots move]
    omega

/-- Exact budget after testing, including a possible early stop. -/
theorem guardResidual (z : Cursor σ α) :
    (D.tested z).blocks.size + (D.slots z - (D.turn z).fee) =
      (D.store z).blocks.size + D.slots z := by
  rw [tested,Method.padded_size]
  have := D.guardSlots z
  omega

theorem guardRoom (live : D.Live z) :
    (D.store z).blocks.size + (D.turn z).fee ≤ 2^31 :=
  Nat.le_trans (Nat.add_le_add_left (D.guardSlots z) _) live.room

theorem moveSize (move : D.Move z t) :
    (D.store t).blocks.size = (D.tested z).blocks.size + D.bodyFee z := by
  rw [tested,Method.padded_size,D.storeSize,D.storeSize,D.movePaid move]
  omega

/-- The entire budget after a successful test is the body charge and
    the suffix budget of the successor selected by the same move. -/
theorem moveResidual (move : D.Move z t) :
    (D.tested z).blocks.size + D.bodyFee z + D.slots t =
      (D.store z).blocks.size + D.slots z := by
  rw [← D.guardResidual z,D.moveSlots move]
  omega

theorem moveRoom (live : D.Live z) (move : D.Move z t) :
    (D.tested z).blocks.size + D.bodyFee z ≤ 2^31 := by
  have room : (D.store z).blocks.size + D.slots z ≤ 2^31 := live.room
  rw [← D.moveResidual move] at room
  exact Nat.le_trans (Nat.le_add_right _ _) room

end Theseus.Framework.JointLoop.Model

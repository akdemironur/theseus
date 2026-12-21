import Theseus.Framework.LowerScopes
import Theseus.Framework.LowerTarget

namespace Theseus.Framework.Lower

variable {p : Program} {m : Memory} {vs : Stack} {k : Pending}

private theorem located (i : Info) (f : Fault) :
    (fault i.atLoc f).image = checked i (.error f) := by cases f <;> rfl

private theorem push_image (i : Info) (v : Checked Value) :
    (push i.atLoc k vs m v).image =
      checked i (do return .live (k.map Cmd.code) ((← v) :: vs) m) := by
  cases v with
  | ok _ => rfl
  | error _ => exact located _ _

private theorem inc_image (site : String) (e : Checked (Memory × Value)) :
    (storeResult site k vs e).image =
      checked (intL site) (do
        let (out, x) ← e
        return .live (k.map Cmd.code) (x :: vs) out) := by
  cases e with
  | ok _ => rfl
  | error f => exact located (intL site) f

private theorem branch_image (site : String) (yes no : Pending) :
    Select (boolR site) (yes.map Cmd.code) (no.map Cmd.code) (k.map Cmd.code) m vs
      (choose site yes no k vs m).image := by
  cases vs with
  | nil => exact .empty
  | cons v vs =>
    simp only [choose]
    cases eq : truth v with
    | error f =>
      change Select _ _ _ _ _ _ (fault (boolR site).atLoc f).image
      rw [located]
      exact .error eq
    | ok b =>
      cases b <;> simp only [Config.image, List.map_append]
      · exact .negative eq
      · exact .positive eq

private theorem combine_image (i : Info) (op : String) (ord : Order) :
    BinaryResult i op ord.rev (k.map Cmd.code) m vs
      (combine i.atLoc i.ty op ord k vs m).image := by
  match vs with
  | [] => exact .empty
  | [_] => exact .single
  | x :: y :: rest =>
    cases ord
    · cases e : binaryOp m i.ty op y x with
      | error f =>
        simp only [combine, e, storeResult, located]
        exact .error rfl e
      | ok pair =>
        simp only [combine, e, storeResult]
        exact .ok rfl e
    · cases e : binaryOp m i.ty op x y with
      | error f =>
        simp only [combine, e, storeResult, located]
        exact .error rfl e
      | ok pair =>
        simp only [combine, e, storeResult]
        exact .ok rfl e

private theorem reserve_image (ord : Order) (d : Init) :
    Step p .all (.live (Cmd.code (.reserve d) :: k.map Cmd.code) vs m)
      (runCmd ord (.reserve d) k vs m).image := by
  apply Step.decl
  cases e : m.reserveLocal d.param with
  | error f =>
    simp only [runCmd,e]
    have h := Declaration.failure (k := k.map Cmd.code) (vs := vs)
      rfl rfl d.val.direct e
    rw [d.val.info, ← located] at h
    exact h
  | ok pair =>
    simp only [runCmd,e]
    have h := Declaration.direct (k := k.map Cmd.code) (vs := vs)
      rfl rfl d.val.direct e
    rw [d.val.info] at h
    exact h

private theorem init_image (ord : Order) (d : Init) (a : Addr) :
    Step p .all (.live (Cmd.code (.init d a) :: k.map Cmd.code) vs m)
      (runCmd ord (.init d a) k vs m).image := by
  apply Step.initLocal
  have scalar : ∀ name, d.param.ty ≠ .record name := by intro; simp [Init.param]
  cases vs with
  | nil => exact .empty
  | cons v tail =>
    cases e : m.initScalar a v with
    | ok out => simp only [runCmd,e]; exact .scalar scalar e
    | error f =>
      simp only [runCmd,e]
      rw [show (fault d.val.site f).image = _ from located (intR d.val.site) f]
      exact .failure scalar e

private theorem test_image (ord : Order) (t : Test) :
    Step p .all (.live (Cmd.code (.compare t) :: k.map Cmd.code) vs m)
      (runCmd ord (.compare t) k vs m).image := by
  cases t with
  | mk site op a b =>
    cases ord with
    | left =>
      have ordinary : BinaryPlan (boolR site) a.emit b.emit op.text
          [.eval a.emit,.eval b.emit,.binary (boolR site) op.text false] := by
        cases a <;> cases op <;> exact .ordinary (by decide) (by decide) rfl
      exact Step.binary ordinary
    | right => exact Step.rightFirst rfl (by cases op <;> rfl)

theorem step_image (h : Flat m) (ord : Order) (c : Cmd) :
    Step p .all (.live (c.code :: k.map Cmd.code) vs m) (runCmd ord c k vs m).image := by
  cases c with
  | enter f =>
    cases f with
    | mk key arg ref outer loop fallback =>
      cases outer <;> exact Step.block
  | startFor l => exact Step.block
  | first l => exact Step.loop
  | iteration l =>
    cases l with
    | mk init test tick temp bypass update stop result =>
      cases update <;> exact Step.block
  | localDecl d => exact Step.seq
  | reserve d => exact reserve_image ord d
  | init d a => exact init_image ord d a
  | guard t act => exact Step.branch
  | branch s a => exact Step.choose (branch_image s [.actBlock a] [.skip])
  | actBlock a => exact Step.block
  | perform act =>
    cases act with
    | cont =>
      simp only [runCmd,Config.image,exit_correct]
      exact Step.cont
    | ret v => exact Step.ret
  | skip => exact Step.skip
  | decideLoop l => exact Step.choose (branch_image l.test.site [.iteration l,.again l] [])
  | again l => exact Step.again
  | evalTick t => exact Step.discard
  | tick t => exact Step.unary
  | inc site =>
    cases vs with
    | nil => exact Step.applyUnary
    | cons v tail =>
      simp only [runCmd,inc_image]
      exact Step.applyUnary
  | evalPlus a => exact Step.discard
  | plus a => exact Step.binary (.assignment (by decide) (by decide) rfl)
  | add s => exact Step.applyBinary (combine_image (intL s) "+=" .right)
  | compare t => exact test_image ord t
  | cmp site op order => exact Step.applyBinary (combine_image (boolR site) op.text order)
  | val v => cases v <;> first | exact Step.lit | exact Step.cast
  | place a =>
    cases a with
    | localInt r =>
      simp only [runCmd]
      rw [show (push r.site k vs m (m.lookup r.decl.id)).image = _ from
        push_image (intL r.site) (m.lookup r.decl.id)]
      exact Step.var
    | field s r d => exact Step.member
  | base r =>
    simp only [runCmd]
    rw [show (push r.site k vs m (m.lookup r.decl.id)).image = _ from
      push_image (recordL r.site) (m.lookup r.decl.id)]
    exact Step.var
  | field s id =>
    cases vs with
    | nil => exact Step.field
    | cons v tail =>
      simp only [runCmd]
      rw [show (push s k tail m (m.member v id)).image = _ from
        push_image (intL s) (m.member v id)]
      exact Step.field
  | load s =>
    cases vs with
    | nil => exact Step.convert
    | cons v tail =>
      simp only [runCmd]
      rw [show (push s k tail m (m.load v)).image = _ from
        push_image (intR s) (m.load v)]
      exact Step.convert
  | discard => exact Step.drop
  | leave =>
    have eq := Step.leave (p := p) (mode := .all) (vs := vs) (k := k.map Cmd.code) (m := m)
    rw [h.cleanup] at eq
    exact eq
  | expire => exact Step.expire
  | resume j =>
    simp only [runCmd,Config.image,exit_correct]
    exact Step.jump
  | frame key =>
    have eq := Step.fall (p := p) (mode := .all) (vs := vs) (k := k.map Cmd.code)
      (m := m) (f := key) (t := .int)
    unfold fallthrough at eq
    simp only [runCmd]
    split <;> rename_i choice <;> simp [choice] at eq <;> exact eq


variable {s t : Config} {n : Nat}

theorem Move.matches (move : Move s t) (ready : Clean s) :
    Step p .all s.image t.image ∧ Ledger.observe s.image t.image = [] := by
  cases move with
  | @take pc vs m ord =>
    refine ⟨?_, silent _ _ _ _⟩
    cases pc with
    | cons c k => exact step_image ready ord c
    | nil =>
      match vs with
      | [] => exact Step.finish
      | [_] => rename_i v; cases v <;> exact Step.finish
      | v :: _ :: _ => cases v <;> exact Step.finish

/-- Every finite typed prefix has the same pending-code image, complete
memory (including generations and liveness), operand stack, outcome and
fault location. No stuttering. The exact cost is the step count. Scalar
code produces no lifetime ledger events. -/
theorem Prefix.simulate (p : Program) (path : Prefix n s t) (ready : Clean s) :
    Steps p .all n s.image t.image ∧ Ledger.Walk p .all s.image [] t.image ∧ Clean t := by
  induction path with
  | refl => exact ⟨.refl,.refl,ready⟩
  | cons move _ ih =>
    obtain ⟨step,event⟩ := move.matches (p := p) ready
    obtain ⟨cost,walk,clean⟩ := ih (move.clean ready)
    have both := Ledger.Walk.cons step walk
    rw [event] at both
    exact ⟨.cons step cost,both,clean⟩

theorem Prefix.universal (path : Prefix n s t) (ready : Clean s)
    {P : State → Prop} (all : ∀ u, Reaches p .all s.image u → P u) : P t.image :=
  all _ (path.simulate p ready).2.1.reaches

theorem Prefix.safe (ready : Clean s)
    (safe : ∀ f, ¬ Reaches p .all s.image (.final (.fault f))) (f : Fault) :
    ¬ Prefix n s (.final (.fault f)) :=
  fun path => safe f (path.simulate p ready).2.1.reaches

theorem Prefix.partialPost (ready : Clean s) {Q : Int → Prop}
    (post : ∀ v, Reaches p .all s.image (.final (.normal v)) → Q v) {v : Int}
    (path : Prefix n s (.final (.normal v))) : Q v :=
  post v (path.simulate p ready).2.1.reaches

end Theseus.Framework.Lower

import Theseus.Run

namespace Theseus

open Memory

private theorem binding_eq {addr : Option Addr} {x : Addr}
    (h : (addr != some x) = false) : addr = some x := by
  cases addr with
  | none => contradiction
  | some y =>
    cases x; cases y
    change (!(_ == _ && _ == _)) = false at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

private theorem successful_lookup (m : Memory) (a : Addr) (b : Block)
    (h : (if a.block = 0 then Except.error (.ub "null pointer")
          else match m.blocks[a.block]? with
            | some (some c) => .ok c
            | _ => .error (.ub "object outside its lifetime") : Except Fault Block) = .ok b) :
    m.blocks[a.block]? = some (some b) := by
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  assumption

/-- [dcl.init]/21, [except.ctor]/3. Successful class member initialization
    transfers its destructor to the containing object. The named child is
    already live, and no field binding or value changes in the transfer. -/
theorem adopted_pending {m out : Memory} {p x : Addr} {t : Param} {name : String}
    (ty : t.ty = .record name) (ref : t.isRef = false)
    (different : p.block ≠ x.block)
    (h : m.initField (.loc p) t (.loc x) = .ok out) :
    ∃ owner f c d, m.blocks[p.block]? = some (some owner) ∧
      owner.fields.find? (·.id == t.id) = some f ∧ out.blocks[p.block]? = some (some owner) ∧
      m.blocks[x.block]? = some (some c) ∧ c.phase = .live ∧ c.destructor = none ∧
      out.blocks[x.block]? = some (some {c with destructor := some d}) ∧
      PendingMember out f d x := by
  simp [Memory.initField, ty, ref] at h
  -- Expose the adoption check without making it part of the public API.
  conv at h => lhs; whnf
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i owner howner
  split at h <;> try contradiction
  rename_i member hmember
  split at h <;> try contradiction
  rename_i slot hslot
  split at h <;> try contradiction
  rename_i ready
  simp [Bool.or_eq_true] at ready
  have root : m.blocks[p.block]? = some (some owner) := by
    conv at howner => lhs; whnf
    split at howner <;> try contradiction
    rename_i b hs
    split at howner <;> try contradiction
    cases howner
    exact successful_lookup m p _ hs
  have sub : m.blocks[x.block]? = some (some member) := by
    conv at hmember => lhs; whnf
    split at hmember <;> try contradiction
    rename_i b hs
    split at hmember <;> try contradiction
    cases hmember
    exact successful_lookup m x _ hs
  have bound := (Array.getElem?_eq_some_iff.mp sub).choose
  have live : member.phase = .live := by
    have hl := ready.2
    cases hp : member.phase <;> rw [hp] at hl <;> first | rfl | contradiction
  repeat' first | contradiction | split at h
  all_goals
    rename_i v hv
    cases h
    have hx : (m.blocks.setIfInBounds x.block (some {member with destructor := some v.1}))[x.block]? =
        some (some {member with destructor := some v.1}) := by simp [bound]
    refine ⟨owner, slot, member, v.1, root, hslot, ?_, sub, live, ready.1.2, hx,
      .registered ready.1.1.1 (binding_eq ready.1.1.2) hx rfl⟩
    simp [Ne.symm different, root]

/-- The result of a successful mem-initializer is adopted before the
    boundary that destroys its temporary arguments. -/
theorem adopted_before_leave {m out : Memory} {parent x : Addr} {t : Param} {name : String}
    (ty : t.ty = .record name) (ref : t.isRef = false) (different : parent.block ≠ x.block)
    (site : fieldOwner m dest = .ok (.loc parent))
    (init : m.initField (.loc parent) t (.loc x) = .ok out)
    (p : Program) (mode : Policy) (i : Info) (k : Code) (vs : Stack) :
    Step p mode (.live (.initField i dest t :: .leave :: k) (.loc x :: vs) m)
      (.live (.leave :: k) vs out) ∧
    ∃ b f d, out.blocks[parent.block]? = some (some b) ∧
      b.fields.find? (·.id == t.id) = some f ∧ PendingMember out f d x := by
  obtain ⟨b, f, _, d, _, found, owner, _, _, _, _, pending⟩ := adopted_pending ty ref different init
  refine ⟨?_, b, f, d, owner, found, pending⟩
  have step : Step p mode (.live (.initField i dest t :: .leave :: k) (.loc x :: vs) m)
      (initializeField i dest t (.leave :: k) (.loc x :: vs) m) := .initField
  simpa [initializeField, pop, Bind.bind, Except.bind, Pure.pure, Except.pure, site, init, checked] using step

/-- The intervening termination of a full-expression may change other
    objects and pop scopes. Only the adopted block matters to this action. -/
theorem PendingMember.preserve {m after : Memory} {x : Addr}
    (pending : PendingMember m f d x) (same : after.blocks[x.block]? = m.blocks[x.block]?) :
    PendingMember after f d x := by
  cases pending with
  | registered ref addr present dtor => exact .registered ref addr (same.trans present) dtor
  | ordinary ref addr present dtor hr he => exact .ordinary ref addr (same.trans present) dtor hr he

private theorem skip_suffix {m : Memory} {later : List Member}
    (waiting : ∀ g ∈ later, ∀ d a, ¬PendingMember m g d a) (k : Code) :
    MemberCleanup m later k k := by
  induction later with
  | nil => exact .nil
  | cons f fs ih =>
    exact .skip (waiting f List.mem_cons_self) (ih fun g mem => waiting g (List.mem_cons_of_mem _ mem))

/-- An independent derivation of rollback order. The newly adopted member
    goes first, followed by the pre-existing plan for the earlier fields.
    The uninitialized suffix adds no work. -/
theorem MemberCleanup.completed_prefix {m : Memory} {earlier later : List Member}
    (plan : MemberCleanup m earlier k code) (pending : PendingMember m f d x)
    (waiting : ∀ g ∈ later, ∀ name a, ¬PendingMember m g name a) :
    MemberCleanup m (earlier ++ f :: later) k (.destroy d (.loc x) :: code) := by
  induction plan with
  | nil => exact .push pending (skip_suffix waiting _)
  | skip no _ ih => exact .skip no ih
  | push prev _ ih => exact .push prev ih

/-- D65. If a temporary throws after the child was adopted, reaching the
    enclosing constructor's registration guard schedules that child first.
    The temporary and its cleanup may have changed other blocks. The guards
    below require only that the parent and child survived and that no later
    member completed. No outer destructor call is scheduled. -/
theorem adopted_rollback {m out after : Memory} {parent x : Addr} {t : Param} {name : String}
    (ty : t.ty = .record name) (ref : t.isRef = false) (different : parent.block ≠ x.block)
    (init : m.initField (.loc parent) t (.loc x) = .ok out)
    (root : m.blocks[parent.block]? = some (some b)) (single : b.elements = none)
    (slot : b.fields.find? (·.id == t.id) = some f) (order : b.fields = earlier ++ f :: later)
    (owner : after.blocks[parent.block]? = out.blocks[parent.block]?)
    (child : after.blocks[x.block]? = out.blocks[x.block]?)
    (waiting : ∀ g ∈ later, ∀ d a, ¬PendingMember after g d a)
    (p : Program) (mode : Policy) (outer : String) (ex : ExceptionObject) (k : Code) (vs : Stack) :
    ∃ d code, PendingMember after f d x ∧
      MemberCleanup after earlier (.endObject (.loc parent) :: .propagate ex :: k) code ∧
      Steps p mode 2 (.live (.propagate ex :: .register outer (.loc parent) :: k) vs after)
        (.live (.destroy d (.loc x) :: code) vs after) := by
  obtain ⟨_, _, _, d, hb, found, keep, _, _, _, _, adopted⟩ := adopted_pending ty ref different init
  rw [root] at hb
  cases hb
  rw [slot] at found
  cases found
  have pending := adopted.preserve child
  obtain ⟨code, plan⟩ : ∃ code,
      MemberCleanup after earlier (.endObject (.loc parent) :: .propagate ex :: k) code :=
    ⟨_, memberCleanup_iff.mpr rfl⟩
  have actions := memberCleanup_iff.mp (plan.completed_prefix pending waiting)
  have suffix : (after.memberActions (.loc parent)).map (fun (d, obj) => Instr.destroy d obj) ++
      .endObject (.loc parent) :: .propagate ex :: k = .destroy d (.loc x) :: code := by
    simpa only [Memory.memberActions, owner.trans keep, single, order] using actions
  refine ⟨d, code, pending, plan, .cons (.unwindCleanup (code := [.destroyMembers (.loc parent)])
    (rest := k) rfl) (.cons ?_ .refl)⟩
  rw [← suffix]
  exact .destroyMembers

/-- The replacement path uses the same reverse prefix order, but the
    final guard retains the parent's storage for a handler to retry. -/
theorem PendingMember.replacement_rollback {m : Memory} {key : ClassKey} {i : Info}
    (pending : PendingMember m f d x)
    (slot : NestedSlot p m key.id key.name key ids)
    (root : m.blocks[key.addr.block]? = some (some b)) (building : b.phase = .constructing)
    (order : b.fields = earlier ++ f :: later)
    (waiting : ∀ g ∈ later, ∀ name a, ¬PendingMember m g name a)
    (mode : Policy) (ex : ExceptionObject) (k : Code) (vs : Stack) :
    ∃ code, MemberCleanup m earlier (.finishClass i key :: .propagate ex :: k) code ∧
      Steps p mode 2 (.live (.propagate ex :: .commitClass i key :: k) vs m)
        (.live (.destroy d (.loc x) :: code) vs m) := by
  obtain ⟨code, plan⟩ : ∃ code,
      MemberCleanup m earlier (.finishClass i key :: .propagate ex :: k) code :=
    ⟨_, memberCleanup_iff.mpr rfl⟩
  have full := plan.completed_prefix pending waiting
  rw [← order] at full
  have phase : AllowedClassAction b.phase (.retire i.atLoc) := by rw [building]; exact .ctorFailure
  exact ⟨code, plan, .cons (.unwindCleanup (code := [.retireClass i key]) (rest := k) rfl)
    (.cons (.retireClass (.nested slot root phase full)) .refl)⟩

namespace MemberRollback

private def value (ty : Ty) : Info := ⟨ty, .prvalue, "D65"⟩
private def loc (ty : Ty) : Info := ⟨ty, .lvalue, "D65"⟩
private def int (n : Int) := Expr.lit (value .int) n
private def receiver (name : String) : Param := ⟨"this", .ptr (.record name), false⟩

/-- D65 and the automatic-local control, using declaration names in place
    of Clang's opaque IDs. T's destructor throws. E's destructor increments
    the caller's counter, which the handler returns. -/
def program (nested : Bool) : Program :=
  let t := Ty.record "T"
  let e := Ty.record "E"
  let x := Ty.record "X"
  let ref : Param := ⟨"E.n", .int, true⟩
  let member : Param := ⟨"X.e", e, false⟩
  let tDtor : Func := ⟨"~T", [receiver "T"], .void,
    .seq [.block [.eval (.raise (value .void) (some (int 1)))]], false⟩
  let eCtor : Func := ⟨"E", [receiver "E", ⟨"r", .int, true⟩, ⟨"arg", t, true⟩], .void,
    .seq [.fieldInit ref (.var (loc .int) "r"), .block []], false⟩
  let self := Expr.cast (value (.ptr e)) "LValueToRValue" (.var (loc (.ptr e)) "this")
  let counted := Expr.member (loc .int) (.unary (loc e) "*" false self) ref.id
  let eDtor : Func := ⟨"~E", [receiver "E"], .void,
    .seq [.block [.eval (.unary (loc .int) "++" false counted)]], true⟩
  let temp := Expr.cast (loc t) "MaterializeTemporaryExpr" (.cast (value t) "NoOp"
    (.cast (value t) "NoOp" (.cast (value t) "CXXBindTemporaryExpr" (.aggregate (value t) .braces []))))
  let make := fun id => Expr.cleanup (value e)
    (.construct (value e) "E" [.var (loc .int) id, temp])
  let xCtor : Func := ⟨"X", [receiver "X", ⟨"X.arg", .int, true⟩], .void,
    .seq [.fieldInit member (make "X.arg"), .block []], false⟩
  let xDtor : Func := ⟨"~X", [receiver "X"], .void, .seq [.block []], true⟩
  let n := Expr.var (loc .int) "n"
  let decl := if nested then Stmt.decl ⟨"x", x, false⟩ (.construct (value x) "X" [n])
              else .decl ⟨"x", e, false⟩ (make "n")
  let main : Func := ⟨"main", [], .int, .block [
    .seq [.decl ⟨"n", .int, false⟩ (int 0)],
    .attempt (.block [.seq [decl]]) [(some ⟨"catch", .int, false⟩,
      .block [.ret (some (.cast (value .int) "LValueToRValue" n))])],
    .ret (some (int 2))], false⟩
  let fs := if nested then [xCtor, xDtor] else []
  let rs : List Record := if nested then [{name := "X", fields := [member], dtor := some "~X"}] else []
  { funcs := [tDtor, eCtor, eDtor] ++ fs ++ [main]
    records := [{name := "T", fields := [], dtor := some "~T"},
      {name := "E", fields := [ref], dtor := some "~E"}] ++ rs }

private theorem saw_one {p : Program}
    (observed : (run p 180 (initial p)).any (fun | .normal n => n == 1 | _ => false) = true) :
    OutcomeOf p (.normal 1) := by
  apply initial_sound (fuel := 180)
  cases hr : run p 180 (initial p) with
  | none => simp [hr] at observed
  | some o =>
    rw [hr] at observed
    cases o <;> simp_all

set_option maxRecDepth 16384 in
theorem member_result : OutcomeOf (program true) (.normal 1) :=
  saw_one (by decide +kernel)

set_option maxRecDepth 16384 in
theorem local_result : OutcomeOf (program false) (.normal 1) :=
  saw_one (by decide +kernel)

end MemberRollback
end Theseus

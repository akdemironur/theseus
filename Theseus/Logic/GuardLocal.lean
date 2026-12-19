import Theseus.Logic.Rules

/-! Local rules for single-argument direct construction, reference
and integer member initialization, access through this, automatic
destructor dispatch and a fresh integer exception. -/

namespace Theseus.Logic
open RollbackTrace
variable {p : Program} {k code : Code} {vs stack : Stack} {i : Info}
    {m mid out : Memory} {a : Addr} {v target w : Value} {e : Expr}
    {id ctor name : String} {isRef : Bool} {n : Int}

theorem Eval.member (base : Eval p e m v mid) (field : mid.member v id = .ok w) :
    Eval p (.member i e id) m w mid := by
  intro k vs
  refine To.step (u := .live (.eval e :: .field i id :: k) vs m) rfl rfl ?_
  refine (base _ _).trans (Segment.one ?_ rfl)
  change [readField i id k (v :: vs) mid] = _
  simp [readField, pop, checked, field, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem Eval.dereference (ptr : Eval p e m v mid) (designate : mid.designate v = .ok w) :
    Eval p (.unary i "*" false e) m w mid := by
  intro k vs
  refine To.step (u := .live (.eval e :: .unary i "*" false :: k) vs m) rfl rfl ?_
  refine (ptr _ _).trans (Segment.one ?_ rfl)
  change [applyUnary i "*" false k (v :: vs) mid] = _
  simp [applyUnary, unaryOp, pop, checked, designate, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Ordinary field initialization. The plan excludes array, base and
temporary-scope initializers. The reference case binds without copying. -/
theorem Exec.intField (arg : Eval p e m v mid)
    (simple : ∀ k vs, evalField none ⟨id,.int,isRef⟩ e k vs m =
      .live (.eval e :: .initField e.info none ⟨id,.int,isRef⟩ :: k) vs m)
    (receiver : fieldOwner mid none = .ok target)
    (write : mid.initField target ⟨id,.int,isRef⟩ v = .ok out) :
    Exec p (.fieldInit ⟨id,.int,isRef⟩ e) m out := by
  intro k vs
  let f : Param := ⟨id,.int,isRef⟩
  refine To.step (u := .live (.evalField none f e :: k) vs m) rfl rfl ?_
  refine To.step (u := .live (.eval e :: .initField e.info none f :: k) vs m) ?_ rfl ?_
  · exact congrArg (fun s => [s]) (simple k vs)
  refine (arg _ _).trans (Segment.one ?_ ?_)
  · change [initializeField e.info none ⟨id,.int,isRef⟩ k (v :: vs) mid] = _
    simp [initializeField, pop, checked, receiver, write, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  · cases v <;> cases isRef <;> rfl

/-- Constructor argument evaluation and fresh dispatch. The destination
is determined by k. The actual setup supplies the body and its continuation. -/
theorem To.constructOne (arg : Eval p e m v mid)
    (launch : launchCtor p i ctor [0] k (v :: vs) mid false = .live code stack out) :
    To p (.live (.eval (.construct i ctor [e]) :: k) vs m) (.live code stack out) := by
  have rest : To p (.live (.eval e :: .construct i ctor [0] :: k) vs m)
      (.live code stack out) := by
    refine (arg _ _).trans (Segment.one ?_ rfl)
    exact congrArg (fun s => [s]) launch
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro t h
  cases h with
  | construct => exact rest
  | ctorOrder _ _ perm =>
    have eq := List.perm_singleton (a := (e,0)) |>.mp perm
    subst_vars
    exact rest

theorem To.register (name : String) (v : Value) :
    To p (.live (.register name v :: k) vs m)
      (.live k (v :: vs) (m.onExit name v)) :=
  Segment.one rfl rfl

/-- The jump into a destructor is observable only with the phase
change on the selected block. Its old generation names the ticket. -/
theorem Segment.enterDestructor {before after : Block}
    (present : m.blocks[a.block]? = some (some before))
    (live : before.phase = .live) (named : name.isEmpty = false)
    (launch : autoDestroy p name (.loc a) k vs m = .live code stack out)
    (still : out.blocks[a.block]? = some (some after))
    (during : after.phase = .destroying) :
    Segment p (.live (.destroy name (.loc a) :: k) vs m) (.live code stack out)
      [.entered ⟨a,before.generation,name⟩] := by
  refine Segment.one (congrArg (fun s => [s]) launch) ?_
  simp [observe, present, still, live, during, named]
  exact ⟨rfl,rfl⟩

/-- Evaluate an integral operand, allocate an exception and enter
propagation. A cleanup escape is deliberately excluded. -/
theorem To.raiseInt (arg : Eval p e m (.num n) mid) (ty : e.info.ty = .int)
    (runtime : mid.inConstant = false)
    (alloc : mid.newException .int (.num n) = .ok (out,v))
    (allowed : escapesCleanup ⟨.int,v⟩ k = false) :
    To p (.live (.eval (.raise i (some e)) :: k) vs m)
      (.live (.propagate ⟨.int,v⟩ :: k) vs out) := by
  refine To.step (u := .live (.eval e :: .throwValue i e.info.ty :: k) vs m) rfl rfl ?_
  refine (arg _ _).trans (Segment.one ?_ rfl)
  change [enterUnwind (throwException i e.info.ty k (.num n :: vs) mid)] = _
  rw [ty, throwValue_iff.mp (ThrowValue.scalar (i := i) (k := k) (vs := vs) runtime (by simp) alloc)]
  simp [enterUnwind, escapingThrow, allowed]

end Theseus.Logic

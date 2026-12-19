import Theseus.Framework.FailedCtor
import Theseus.Framework.FailedDispose
import Theseus.Framework.OrderedRefMode

namespace Theseus.Framework.Failure
open Logic Lean Meta Elab Tactic
open scoped CoreLife.Validator

/-- Only propose the missing constructor arguments of an equality.
Reducing an entire accumulating memory in elaborator unification is
expensive. Re-check the filled equation by kernel reflexivity. -/
private def propose : Nat → Lean.Expr → Lean.Expr → MetaM Unit
  | 0, _, _ => throwError "unresolved initializer result"
  | n+1, actual, pattern => do
    let pattern ← instantiateMVars pattern
    if !pattern.hasExprMVar then return
    if pattern.isMVar then
      unless ← isDefEqGuarded pattern actual do throwError "ill-typed initializer result"
      return
    let .ok v := Kernel.whnf (← getEnv) (← getLCtx) actual
      | throwError "initializer result does not reduce"
    unless pattern.getAppFn == v.getAppFn && pattern.getAppNumArgs == v.getAppNumArgs do
      throwError "expected {pattern.getAppFn} in the initializer result"
    for x in v.getAppArgs, y in pattern.getAppArgs do
      propose n x y

elab "cpp_ctor_eq" : tactic => withMainContext do
  let some (_,lhs,rhs) := (← instantiateMVars (← getMainTarget)).eq?
    | throwError "expected a local equation"
  propose 5 lhs rhs
  evalTactic (← `(tactic| lifetime_eq))

theorem Build.enter {p : Program} {m out : Memory} {k code : Code} {vs stack : Stack}
    {arg : Theseus.Expr} {v : Value} {i : Info} {d : String}
    {xs : List RollbackTrace.Ticket} {Q : TracePost}
    (read : Eval p arg m v m)
    (launch : launchCtor p i d [0] k (v :: vs) m false = .live code stack out)
    (next : Build p (.live code stack out) xs Q) :
    Build p (.live (.eval (.construct i d [arg]) :: k) vs m) xs Q :=
  next.step (To.constructOne read launch)

macro "cpp_ctor_var" : tactic =>
  `(tactic| (apply Eval.var; cpp_ctor_eq))

theorem Unwind.escaping {p : Program} {m : Memory} {k rest : Code} {vs : Stack}
    {ex : ExceptionObject} {xs : List RollbackTrace.Ticket} {R : List RollbackTrace.Ticket → State → Prop}
    (scan : nextUnwind ex k = .cleanup [.leave] rest) (empty : m.actions = [])
    (next : Unwind p (.live (.propagate ex :: rest) vs m.leave) xs R) :
    Unwind p (.live (.propagate ex :: k) vs m) xs R :=
  next.step (Arguments.propagate scan empty)

theorem resumed {p : Program} {m : Memory} {k rest : Code} {vs : Stack}
    (scan : unwind .ret k = .leave :: .jump .ret :: rest)
    (empty : m.actions = []) :
    To p (.live (.jump .ret :: k) vs m) (.live (.jump .ret :: rest) vs m.leave) := by
  refine To.step ?_ rfl (Arguments.leave empty)
  change [State.live (unwind .ret k) vs m] = _
  rw [scan]

theorem evaluate {p : Program} {m : Memory} {k : Code} {vs : Stack}
    {e : Theseus.Expr} {z : Int} {s : State} (read : Source.Reads p (Source.Access m) e z)
    (tail : To p (.live (.jump .ret :: k) (.num z :: vs) m) s) :
    To p (.live (.exec (.ret (some e)) :: k) vs m) s :=
  (Arguments.ret (read m (fun _ _ h => h))).trans tail

theorem receive {p : Program} {ex : ExceptionObject} {m out : Memory} {id : String}
    {body : List Stmt} {v : Value} {k : Code} {vs saved : Stack} {s : State}
    (ty : ex.ty = .int) (read : m.load ex.loc = .ok v)
    (bind : m.enter.bind id false v (some .int) = .ok out)
    (tail : To p (.live (body.map Instr.exec ++ .leave :: .leave :: .endCatch ex :: k) saved out.enter) s) :
    To p (.live (.propagate ex :: .handler [(some ⟨id,.int,false⟩,.block body)] saved :: k) vs m) s :=
  (Arguments.catchInt ty read bind).trans (Arguments.block.trans tail)

theorem release {p : Program} {ex : ExceptionObject} {m out : Memory}
    {k : Code} {vs : Stack} {s : State}
    (done : releaseException ex (.jump .ret :: k) vs m =
      .live (.jump .ret :: k) vs out)
    (tail : To p (.live (.jump .ret :: k) vs out) s) :
    To p (.live (.jump .ret :: .endCatch ex :: k) vs m) s :=
  (Arguments.endCaught done).trans tail

theorem leaving {p : Program} {m : Memory} {k rest : Code} {vs : Stack} {s : State}
    (scan : unwind .ret k = .leave :: .jump .ret :: rest)
    (empty : m.actions = [])
    (tail : To p (.live (.jump .ret :: rest) vs m.leave) s) :
    To p (.live (.jump .ret :: k) vs m) s :=
  (resumed scan empty).trans tail

theorem readRestored {p : Program} {m out : Memory} {a : Addr} {b : Block}
    {n : Int} {i j : Info} {id : String}
    (borrow : HasInt out a b n)
    (lookup : m.lookup id = .ok (.loc a))
    (same : m.blocks[a.block]? = out.blocks[a.block]?) (runtime : m.constantFloor = none) :
    Source.Reads p (Source.Access m) (.cast i "LValueToRValue" (.var j id)) n :=
  Source.Reads.localInt lookup (borrow.transport same runtime).load

macro "cpp_restored " h:term:arg : tactic =>
  `(tactic| repeat' first
    | (apply readRestored $h <;> lifetime_eq)
    | (apply Source.Reads.localInt
       case lookup => cpp_scope_eq
       case load => cpp_scope_eq)
    | cpp_read_step
    | (unfold Fits; decide +kernel))

theorem expected {p : Program} {m : Memory} {n result : Int}
    (empty : m.actions = []) (answer : n = result) :
    To p (.live [.jump .ret,.endCall "main" .int] [.num n] m) (.final (.normal result)) := by
  subst result
  exact Arguments.mainReturn empty

macro "cpp_failed_handler" : tactic =>
  `(tactic| (
    apply Handler.ready
    case' order =>
      apply Inventory.mk
      all_goals try first | rfl | decide +kernel
    case' restored => cpp_live_int
    case' value => try lifetime_eq
    case' generation => try lifetime_eq
    case' reclaimed => try unfold Reclaimed; lifetime_eq
    case' frame => try cpp_kept
    case' tail =>
      intro b live
      apply receive
      case ty => cpp_ctor_eq
      case read => cpp_ctor_eq
      case bind => cpp_ctor_eq
      apply evaluate
      case' read => cpp_restored live
      case' tail =>
        repeat first
          | (apply release; case done => cpp_ctor_eq)
          | (apply leaving
             case scan => cpp_ctor_eq
             case empty => lifetime_eq)
        apply expected
        case empty => lifetime_eq
        case' answer => try lifetime_eq))

macro "cpp_pending" : tactic =>
  `(tactic| (
    apply Aborted.mk
    case present => cpp_ctor_eq
    case active => cpp_ctor_eq
    case unpublished => cpp_ctor_eq
    case object => cpp_ctor_eq
    repeat
      apply Pending.skip
      case owned => rfl
      case bound => cpp_ctor_eq
      case present => cpp_ctor_eq
      case storage => cpp_ctor_eq
      case absent => cpp_ctor_eq
      case inactive => first | exact .inl rfl | exact .inr rfl
    apply Pending.taken
    repeat
      apply Completed.cons
      case owned => rfl
      case bound => cpp_ctor_eq
      case present => cpp_ctor_eq
      case storage => cpp_ctor_eq
      case live => cpp_ctor_eq
      case named => cpp_ctor_eq
      case explicit => rfl
      case valid => exact of_decide_eq_true rfl
    exact Completed.nil))

macro "cpp_member_body" : tactic =>
  `(tactic| first
    | exact ExecList.braced .nil rfl
    | (apply overwrite
       case value => cpp_order_read
       case dest =>
         apply Eval.member
         case base =>
           apply Eval.dereference
           case ptr =>
             apply Eval.cast
             · cpp_ctor_var
             · decide
             · cpp_ctor_eq
           case designate => cpp_ctor_eq
         case field => cpp_ctor_eq
       case valid => cpp_live_int))

elab "cpp_retire_member" : tactic => withMainContext do
  let_expr Retire p xs _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected destructor obligations"
  let_expr List.cons _ t _ := ← whnf xs | throwError "no pending receiver"
  let key ← mkAppM ``RollbackTrace.Ticket.dtor #[t]
  let query ← mkAppM ``definition #[p,key]
  unless (← whnf query).isAppOf ``Except.ok do throwError "unknown destructor {key}"
  let f ← Term.exprToSyntax (← mkAppM ``checked #[query, ← mkEqRefl (mkConst ``Bool.true)])
  evalTactic (← `(tactic| (
    apply Retire.explicit $f
    case present => cpp_ctor_eq
    case live => cpp_ctor_eq
    case generation => cpp_ctor_eq
    case _dtor => cpp_ctor_eq
    case named => cpp_ctor_eq
    case notMain => exact of_decide_eq_true rfl
    case launch => intros; lifetime_eq
    case body => cpp_member_body
    case quiet => cpp_ctor_eq
    case leaf => cpp_ctor_eq)))

macro "cpp_failed_build" : tactic =>
  `(tactic| first
    | refine Begin.step Arguments.block ?_
    | refine Begin.step Arguments.seq ?_
    | refine Begin.step Arguments.attempt ?_
    | refine Begin.step (Arguments.declLit rfl rfl) ?_
    | (apply Begin.borrow
       case reference => rfl
       case live => cpp_live_int)
    | refine Build.localObject rfl ?_
    | (apply Build.enter
       case read => cpp_ctor_var
       case launch => cpp_ctor_eq)
    | refine Build.step Arguments.seq ?_
    | refine Build.step Arguments.block ?_
    | refine Build.child rfl ?_
    | (apply Build.scalar
       case value => cpp_ctor_var
       case simple => intros; rfl
       case receiver => cpp_ctor_eq
       case write => cpp_ctor_eq)
    | refine Build.step (Arguments.leave (by lifetime_eq)) ?_
    | refine Build.fall (of_decide_eq_true rfl) (by lifetime_eq) ?_
    | apply Build.drop
    | apply Build.barrier
    | apply Build.register
    | (apply Build.publish
       case ty => rfl
       case owned => rfl
       case receiver => cpp_scope_eq
       case adopt => cpp_scope_eq
       case present => cpp_scope_eq
       case named => cpp_scope_eq)
    | (apply Build.raise
       case read => cpp_scope_read
       case ty => rfl
       case runtime => lifetime_eq
       case alloc => cpp_ctor_eq
       case allowed => lifetime_eq))

macro "cpp_failed_cleanup" : tactic =>
  `(tactic| first
    | (apply Unwind.escaping
       case scan => cpp_ctor_eq
       case empty => lifetime_eq)
    | (apply Unwind.abort
       case broken => cpp_pending
       case debt => rfl
       case cleanup =>
         repeat cpp_retire_member
         exact Retire.nil)
    | (apply Unwind.caught; cpp_failed_handler))

elab "cpp_unwind_label" : tactic => withMainContext do
  let g ← getMainGoal
  let .str _ tag ← g.getTag | return
  let label := match tag with
    | "order" => `failure.memberInventory
    | "called" => `failure.destructorOrder
    | "skipped" => `failure.failedReceivers
    | "value" => `failure.restoredValue
    | "tail" | "answer" => `failure.handlerResult
    | _ => `failure.continuation
  g.setTag label

/-- Verify a local construction that fails, unwinds completed members and
returns from an integer handler. Unsolved conditions remain in Lean. -/
macro "cpp_unwind" : tactic =>
  `(tactic| focus
    refine beginMain rfl ?_
    repeat cpp_failed_build
    repeat cpp_failed_cleanup
    all_goals cpp_unwind_label)

end Theseus.Framework.Failure

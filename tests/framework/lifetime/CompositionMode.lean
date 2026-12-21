import Theseus.Framework.LifetimeComposition
import Theseus.Framework.BoundaryMode

/-! Derive the stronger certificates at source-level points. Rules reuse
    the existing expression, constructor, destructor and handler proofs.
    The tactic proposes cuts and field lookups. Every equation, permission
    side condition and frame comparison remains a Lean proof obligation. -/
namespace Composition
open Theseus Logic RollbackTrace Framework Framework.Failure Framework.LifetimeComposition
open scoped CoreLife.Validator

variable {p : Program} {s t : State} {m out : Memory} {k : Code} {vs : Stack}
  {xs : List Ticket} {post : LifetimeComposition.Result} {f : Param} {i : Info} {a : Addr}
  {b : Block} {ctor name d : String} {arg : Expr}

theorem directField
    (direct : setupField f (.construct i ctor [arg]) = .evalField none f (.construct i ctor [arg]))
    (next : Acquire p (.live (.eval (.construct i ctor [arg]) :: .initField i none f :: k)
      vs m) xs post) :
    Acquire p (.live (.exec (.fieldInit f (.construct i ctor [arg])) :: k) vs m) xs post := by
  apply Acquire.step _ next
  refine To.step (u := .live (.evalField none f (.construct i ctor [arg]) :: k) vs m) ?_ rfl
    (Segment.one rfl rfl)
  exact congrArg (fun cmd => [State.live (cmd::k) vs m]) direct

theorem fall (ordinary : name ≠ "main") (quiet : m.actions = [])
    (next : Acquire p (.live k (.unit :: vs) m.leave) xs post) :
    Acquire p (.live (.endCall name .void :: k) vs m) xs post := by
  refine next.step (To.step ?_ rfl (Arguments.leave quiet))
  change [fallthrough name .void k vs m] = _
  simp [fallthrough,ordinary]
  rfl

theorem publish {target : Value}
    (ty : f.ty = .record name) (owned : f.isRef = false)
    (receiver : fieldOwner m none = .ok target)
    (adopt : m.initField target f (.loc a) = .ok out)
    (present : out.blocks[a.block]? = some (some b))
    (named : b.destructor = some d)
    (next : Acquire p (.live k vs out) (⟨a,b.generation,d⟩ :: xs) post) :
    Acquire p (.live (.initField i none f :: k) (.loc a :: vs) m) xs post := by
  refine next.adopt (Segment.one ?_ ?_)
  · change [initializeField i none f k (.loc a :: vs) m] = _
    simp [initializeField,pop,receiver,adopt,Bind.bind,Except.bind,Pure.pure,Except.pure,Theseus.checked]
  · simp [observe,owned,ty,present,named]

theorem reserve
    (fresh : startLocal f (.construct i ctor [arg]) k vs m =
      .live (.eval (.construct i ctor [arg]) :: .initLocal i f a :: k) vs out)
    (next : Acquire p (.live (.eval (.construct i ctor [arg]) :: .initLocal i f a :: k) vs out)
      xs post) :
    Acquire p (.live (.exec (.decl f (.construct i ctor [arg])) :: k) vs m) xs post :=
  next.step (Segment.one (congrArg (fun t => [t]) fresh) rfl)

theorem raise {n : Int} {v : Value}
    (read : Source.Reads p (Source.Access m) arg n) (ty : arg.info.ty = .int)
    (runtime : m.inConstant = false)
    (alloc : m.newException .int (.num n) = .ok (out,v))
    (allowed : escapesCleanup ⟨.int,v⟩ (.drop :: k) = false)
    (release : Release p ⟨.int,v⟩ (.live (.propagate ⟨.int,v⟩ :: .drop :: k) vs out) xs
      (fun lost idle => post xs lost idle ⟨.int,v⟩)) :
    Acquire p (.live (.exec (.eval (.raise i (some arg))) :: k) vs m) xs post :=
  Acquire.fail (To.step rfl rfl
    (To.raiseInt (read m (fun _ _ h => h)) ty runtime alloc allowed)) release

theorem drop {v : Value} (next : Acquire p (.live k vs m) xs post) :
    Acquire p (.live (.drop :: k) (v :: vs) m) xs post :=
  next.step (Segment.one rfl rfl)

theorem gate (next : Acquire p (.live k vs m) xs post) :
    Acquire p (.live (.barrier :: k) vs m) xs post :=
  next.step (Segment.one rfl rfl)

theorem enterCtor {v : Value} {code : Code} {stack : Stack}
    (read : Eval p arg m v m)
    (launch : launchCtor p i d [0] k (v :: vs) m false = .live code stack out)
    (next : Acquire p (.live code stack out) xs post) :
    Acquire p (.live (.eval (.construct i d [arg]) :: k) vs m) xs post :=
  next.step (To.constructOne read launch)

theorem scalar {v obj : Value} {id : String} {isRef : Bool}
    (value : Eval p arg m v m)
    (simple : ∀ k vs, evalField none ⟨id,.int,isRef⟩ arg k vs m =
      .live (.eval arg :: .initField arg.info none ⟨id,.int,isRef⟩ :: k) vs m)
    (receiver : fieldOwner m none = .ok obj)
    (write : m.initField obj ⟨id,.int,isRef⟩ v = .ok out)
    (next : Acquire p (.live k vs out) xs post) :
    Acquire p (.live (.exec (.fieldInit ⟨id,.int,isRef⟩ arg) :: k) vs m) xs post :=
  next.step (Exec.intField value simple receiver write k vs)

macro "compose_start" : tactic =>
  `(tactic| first
    | refine LifetimeComposition.Begin.step Arguments.block ?_
    | refine LifetimeComposition.Begin.step Arguments.seq ?_
    | refine LifetimeComposition.Begin.step Arguments.attempt ?_
    | refine LifetimeComposition.Begin.step (Arguments.declLit rfl rfl) ?_
    | (apply LifetimeComposition.Begin.borrow
       case reference => rfl
       case live => cpp_live_int)
    | refine reserve rfl ?_
    | (apply enterCtor
       case read => cpp_ctor_var
       case launch => cpp_ctor_eq)
    | refine Acquire.step Arguments.seq ?_
    | refine Acquire.step Arguments.block ?_
    | refine directField rfl ?_
    | (apply scalar
       case value => cpp_ctor_var
       case simple => intros; rfl
       case receiver => cpp_ctor_eq
       case write => cpp_ctor_eq)
    | refine Acquire.step (Arguments.leave (by lifetime_eq)) ?_
    | refine fall (of_decide_eq_true rfl) (by lifetime_eq) ?_
    | apply drop
    | apply gate
    | refine Acquire.step (To.register _ _) ?_
    | (apply publish
       case ty => rfl
       case owned => rfl
       case receiver => cpp_scope_eq
       case adopt => cpp_scope_eq
       case present => cpp_scope_eq
       case named => cpp_scope_eq)
    | (apply raise
       case read => cpp_scope_read
       case ty => rfl
       case runtime => lifetime_eq
       case alloc => cpp_ctor_eq
       case allowed => lifetime_eq))


open Lean Meta Elab Tactic

elab "compose_leaf" : tactic => withMainContext do
  let_expr Leaf p t _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected a destructor leaf"
  let key ← mkAppM ``Ticket.dtor #[t]
  let query ← mkAppM ``definition #[p,key]
  unless (← whnf query).isAppOf ``Except.ok do throwError "unknown destructor {key}"
  let f ← Term.exprToSyntax (← mkAppM ``Framework.checked #[query, ← mkEqRefl (mkConst ``Bool.true)])
  evalTactic (← `(tactic| (
    apply Leaf.explicit $f
    case present => cpp_ctor_eq
    case storage => cpp_ctor_eq
    case nz => exact of_decide_eq_true rfl
    case live => cpp_ctor_eq
    case generation => cpp_ctor_eq
    case registered => cpp_ctor_eq
    case named => cpp_ctor_eq
    case notMain => exact of_decide_eq_true rfl
    case launch => intros; lifetime_eq
    case body => cpp_member_body
    case quiet => cpp_ctor_eq
    case leaf => cpp_ctor_eq
    case unchanged => lifetime_eq)))

theorem later {x : Ticket}
    (head : out.blocks[x.addr.block]? = m.blocks[x.addr.block]?)
    (tail : ∀ y ∈ xs, out.blocks[y.addr.block]? = m.blocks[y.addr.block]?) :
    ∀ y ∈ x :: xs, out.blocks[y.addr.block]? = m.blocks[y.addr.block]? := by
  intro y mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact head
  exact tail _ mem

macro "compose_sweep" : tactic =>
  `(tactic| (
    repeat
      apply Sweep.cons
      case head => compose_leaf
      case waiting =>
        repeat
          apply later
          case head => lifetime_eq
        exact fun _ mem => by cases mem
    exact Sweep.nil
    all_goals lifetime_eq))

macro "compose_release" : tactic =>
  `(tactic| first
    | (apply Release.leave
       case scan => cpp_ctor_eq
       case quiet => lifetime_eq)
    | (apply Release.abort
       case broken => cpp_pending
       case nz => exact of_decide_eq_true rfl
       case debt => rfl
       case calls => compose_sweep
       case root => lifetime_eq))



def Prior (m out : Memory) (a : Addr) (n : Nat) :=
  ∀ j, j < n → a.block ≠ j → out.blocks[j]? = m.blocks[j]?

theorem Prior.succ {n : Nat} (slot : a.block = n ∨ out.blocks[n]? = m.blocks[n]?)
    (before : Prior m out a n) : Prior m out a (n+1) := by
  intro j lt ne
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp lt) with rfl|lt
  · exact slot.resolve_left ne
  exact before _ lt ne

theorem keep (scopes : out.scopes = m.scopes.tail) (prior : Prior m out a m.blocks.size) :
    Retained (outside m a) m out := by
  refine ⟨?_,?_,fun j h => prior j h.1 h.2⟩
  · exact List.tail_suffix _
  · rw [scopes]
    exact List.suffix_refl _

theorem freed {others : List Addr} (slot : out.blocks[a.block]? = some none)
    (tail : ∀ z ∈ others, out.blocks[z.block]? = some none) :
    ∀ z ∈ a :: others, out.blocks[z.block]? = some none := by
  intro z mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact slot
  exact tail _ mem

theorem caught {loc : Value} {goal : Expect} {payload : Int} {expected idle : List Addr}
    {g : Nat} {lost : List Ticket} {id : String} {body : Stmt} {saved : Stack} {z : Int}
    (order : Inventory p goal xs lost)
    (unstarted : idle = expected)
    (separate : ((xs ++ lost).map (·.addr.block) ++ idle.map Addr.block).Nodup)
    (code : out.load loc = .ok (.num payload))
    (restored : HasInt out a b z) (value : z = goal.restored) (generation : b.generation = g)
    (reclaimed : Reclaimed m out ⟨.int,loc⟩) (frame : Retained (outside m a) m out)
    (released : Released out xs lost expected)
    (tail : ∀ c, HasInt out a c z →
      Boundary.Returned p (.live (.propagate ⟨.int,loc⟩ ::
        .handler [(some ⟨id,.int,false⟩,body)] saved :: k) vs out) goal.answer) :
    Caught p goal payload expected m a g xs lost idle ⟨.int,loc⟩
      (.live (.propagate ⟨.int,loc⟩ :: .handler [(some ⟨id,.int,false⟩,body)] saved :: k) vs out) := by
  subst z
  exact ⟨order,unstarted,separate,loc,id,body,saved,k,vs,out,b,rfl,rfl,code,restored,generation,
    reclaimed,frame,unstarted.symm ▸ released,tail⟩

macro "compose_caught" : tactic =>
  `(tactic| (
    apply Release.ready
    apply caught
    case order =>
      apply Inventory.mk
      all_goals first | rfl | decide +kernel
    case' unstarted => try lifetime_eq
    case separate => decide +kernel
    case code => lifetime_eq
    case restored => cpp_live_int
    case value => lifetime_eq
    case generation => lifetime_eq
    case reclaimed => unfold Reclaimed; lifetime_eq
    case frame =>
      apply keep
      · lifetime_eq
      · repeat
          apply Prior.succ
          focus first | (left; lifetime_eq) | (right; lifetime_eq)
        exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    case released =>
      unfold Released
      repeat
        apply freed
        case slot => lifetime_eq
      exact fun _ mem => by cases mem
    case tail =>
      intro c live
      apply Boundary.Returned.receive
      case read => cpp_ctor_eq
      case bind => cpp_ctor_eq
      apply Boundary.Returned.ret
      case read => cpp_restored live
      repeat first
        | (apply Boundary.Returned.release; case release => cpp_ctor_eq)
        | (apply Boundary.Returned.leave
           case scan => cpp_ctor_eq
           case quiet => lifetime_eq)
      apply Boundary.Returned.done
      case quiet => lifetime_eq
      case empty => unfold Boundary.Empty; lifetime_eq
      case answer => rfl))

macro "compose_recovery" : tactic =>
  `(tactic| (
    refine ⟨_,rfl,?_⟩
    repeat compose_start
    repeat compose_release
    compose_caught))

end Composition

import Theseus.KernelEq
import Theseus.Framework.Cleanup
import Theseus.Framework.SelectionMode

/-! Prove the reservation, constructor call, field initialization and
registration of an automatic object. The lifetime_eq tactic builds
kernel reflexivity terms for dispatch equalities. -/
namespace Theseus.Framework
open Logic

/-- A direct automatic object declared through a one-argument constructor.
The signature and continuation are checked by the actual dispatch below. -/
structure Construction (p : Program) where
  localVar : Param
  info : Info
  key : String
  arg : Expr
  ctor : Definition p
  owner : Layout p

def construction (p : Program) (s : Stmt) : Except (List String) (Construction p) := do
  let .seq [.decl x (.construct i key [arg])] := s
    | throw ["expected a single direct object declaration"]
  let .record owner := x.ty | throw ["expected a record type", x.id]
  let name := match key.toList with
    | '{' :: '}' :: cs => String.ofList cs
    | _ => key
  return ⟨x,i,key,arg,← definition p name,← layout p owner⟩

namespace Construction
variable {p : Program} {m built out : Memory} {v : Value} (c : Construction p)

def source : Stmt := .seq [.decl c.localVar (.construct c.info c.key [c.arg])]
def dtor := c.owner.record.dtor.getD ""

/-- A successful reservation and entry still have to be proved. -/
def slot (m : Memory) : Memory × Addr := (m.reserveLocal c.localVar).toOption.getD (m,Addr.null)
def receiver (m : Memory) (v : Value) : Memory :=
  match launchCtor p c.info c.key [0] [.initLocal c.info c.localVar (c.slot m).2] [v]
      (c.slot m).1 false with
  | .live _ _ entry => entry
  | .final _ => m

def continuation (a : Addr) (k : Code) : Code :=
  .endCall c.ctor.key .void :: barrier c.ctor.fn.nonThrowing
    (.drop :: .register c.dtor (.loc a) :: .initLocal c.info c.localVar a :: k)

theorem execute
    (start : ∀ k vs, startLocal c.localVar (.construct c.info c.key [c.arg]) k vs m =
      .live (.eval (.construct c.info c.key [c.arg]) ::
        .initLocal c.info c.localVar (c.slot m).2 :: k) vs (c.slot m).1)
    (arg : Eval p c.arg (c.slot m).1 v (c.slot m).1)
    (launch : ∀ k vs, launchCtor p c.info c.key [0] (.initLocal c.info c.localVar (c.slot m).2 :: k)
        (v :: vs) (c.slot m).1 false =
      .live (.exec c.ctor.fn.body :: c.continuation (c.slot m).2 k) vs (c.receiver m v))
    (body : Exec p c.ctor.fn.body (c.receiver m v) built)
    (notMain : c.ctor.key ≠ "main") (release : built.actions = [])
    (install : built.leave.onExit c.dtor (.loc (c.slot m).2) = out)
    (done : ∀ k vs, finishLocal c.info c.localVar (c.slot m).2 k (.loc (c.slot m).2 :: vs) out =
      .live k vs out) :
    Exec p c.source m out := by
  intro k vs
  let a := (c.slot m).2
  let final := Instr.initLocal c.info c.localVar a :: k
  let tail := Instr.drop :: .register c.dtor (.loc a) :: final
  refine To.step (u := .live (.exec (.decl c.localVar (.construct c.info c.key [c.arg])) :: k) vs m)
    rfl rfl ?_
  refine To.step (congrArg (fun t => [t]) (start k vs)) rfl ?_
  refine (To.constructOne arg (launch k vs)).trans ((body _ _).trans ?_)
  refine To.step (u := .live (.leave :: barrier c.ctor.fn.nonThrowing tail) (.unit :: vs) built) ?_ rfl ?_
  · change [fallthrough c.ctor.key .void _ _ _] = _
    simp [fallthrough,notMain]
    rfl
  have pass : To p (.live (barrier c.ctor.fn.nonThrowing tail) (.unit :: vs) built.leave)
      (.live tail (.unit :: vs) built.leave) := by
    cases c.ctor.fn.nonThrowing
    · exact .refl
    · exact Segment.one rfl rfl
  refine (To.leave release).trans (pass.trans ?_)
  refine To.step (u := .live (.register c.dtor (.loc a) :: final) vs built.leave) rfl rfl ?_
  refine (To.register _ _).trans ?_
  rw [show built.leave.onExit c.dtor (.loc a) = out from install]
  exact Segment.one (congrArg (fun t => [t]) (done k vs)) rfl

theorem sequence {ss : List Stmt} (steps : ExecList p ss m out) :
    Exec p (.seq ss) m out :=
  fun _ _ => To.step rfl rfl steps.run

theorem empty : Exec p (.block []) m m :=
  fun _ _ => To.step rfl rfl (To.leave rfl)

def initResult (m : Memory) (f : Param) (v : Value) : Checked Memory := do
  m.initField (← fieldOwner m none) f v

def initialized (m : Memory) (f : Param) (v : Value) : Memory :=
  (initResult m f v).toOption.getD m

/-- A compact proposed value for source bindings. An Eval proof below
still checks that the expression produces it in the given memory. -/
def input (m : Memory) : Expr → Value
  | .lit i n => literal i n
  | .var _ name => (m.lookup name).toOption.getD .uninit
  | .cast i cast (.var _ name) =>
    ((m.lookup name).bind (castValue m i.ty cast)).toOption.getD .uninit
  | _ => .uninit

theorem field {e : Expr} {id : String} {isRef : Bool} {ss : List Stmt}
    (read : Eval p e m (input m e) m)
    (plan : ∀ k vs, evalField none ⟨id,.int,isRef⟩ e k vs m =
      .live (.eval e :: .initField e.info none ⟨id,.int,isRef⟩ :: k) vs m)
    (ok : initResult m ⟨id,.int,isRef⟩ (input m e) = .ok (initialized m ⟨id,.int,isRef⟩ (input m e)))
    (tail : ExecList p ss (initialized m ⟨id,.int,isRef⟩ (input m e)) out) :
    ExecList p (.fieldInit ⟨id,.int,isRef⟩ e :: ss) m out := by
  cases owner : fieldOwner m none with
  | error fault => simp [initResult,owner,Bind.bind,Except.bind] at ok
  | ok obj =>
    simp only [initResult,owner,Bind.bind,Except.bind] at ok
    exact .cons (Exec.intField read plan owner ok) tail

end Construction

open scoped CoreLife.Validator
macro "cpp_ctor_argument" : tactic =>
  `(tactic| first
    | exact Eval.lit
    | (apply Eval.var; rfl')
    | (apply Eval.cast
       · apply Eval.var; rfl'
       · decide
       · first | lifetime_eq | rfl'))

local syntax "cpp_ctor_fields" : tactic
macro_rules
| `(tactic| cpp_ctor_fields) =>
  `(tactic| (apply Construction.sequence
             repeat
               apply Construction.field
               · cpp_ctor_argument
               · intros; rfl'
               · lifetime_eq
             exact .cons Construction.empty .nil))

private def ctorSite : Stmt → String
  | .seq [.decl _ (.construct i ..)] => i.atLoc
  | _ => ""

open Lean Meta Elab Tactic in
elab "cpp_construct" : tactic => withMainContext do
  let_expr Exec p s _ _ := ← instantiateMVars (← getMainTarget)
    | throwError "expected Exec on an automatic object declaration"
  let prior := (← getGoals).drop 1
  let program ← Term.exprToSyntax p
  let source ← Term.exprToSyntax s
  evalTactic (← `(tactic| (
    apply Construction.execute (cpp_select% (construction $program $source))
    case' start => try (intros; rfl')
    case' arg => try cpp_ctor_argument
    case' launch => try (intros; lifetime_eq)
    case' body => try cpp_ctor_fields
    case' notMain => try decide
    case' release => try lifetime_eq
    case' install => try first | lifetime_eq | rfl'
    case' done => try (intros; rfl'))))

  if let some loc := getStringValue? (← whnf (← mkAppM ``ctorSite #[s])) then
    for g in ← getGoals do
      unless prior.contains g || loc.isEmpty do
        g.setTag ((← g.getTag) ++ Name.mkSimple loc)

end Theseus.Framework

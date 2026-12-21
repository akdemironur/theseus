import Theseus.Framework.ScalarBind
import Theseus.Framework.ScalarOrders
import Theseus.Framework.ScalarRead

/-! Read-only integer functions with a trailing scalar return. The layout
    can place the pointer, length and additional values in any order.
    The operational contract supplies a finite segment. Its indexed
    projection passes the same slice and an arbitrary caller frame on. -/
noncomputable section
namespace Theseus.Framework.Buffer.Scalar
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

abbrev Layout (α : Type) := Addr → Nat → α → List Arg

/-- Values in the source signature's order. Names come from the selected
    definition. Mapping over the supplied list preserves its full length
    so the signature check rejects both missing and surplus arguments. -/
inductive Operand where
  | ptr (a : Addr)
  | int (x : Int)

def layoutOf {p : Program} {α : Type} (d : Definition p)
    (values : Addr → Nat → α → List Operand) : Layout α := fun a n x =>
  (values a n x).zipIdx.map fun (v,i) =>
    let id := (d.fn.params[i]?.map Param.id).getD ""
    match v with
    | .ptr b => Arg.ptr id b
    | .int y => Arg.int id y

def Returns (p : Program) (c : View) (n : Nat) (answer : Int) (e : Expr)
    (ρ : Env) (t : Nat) : Prop :=
  ∃ ds ps, ρ = [ds,ps] ∧ t = n ∧ Reads p c ρ e (.num answer)

def Body (p : Program) (c : View) (args : List Arg) (cost : Nat) (answer : Int) :
    Stmt → Prop
  | .block ss =>
    match ss.getLast? with
    | some (.ret (some e)) =>
      Run p c ([] :: env args) args.length ss.dropLast (Returns p c cost answer e)
    | _ => False
  | _ => False

variable {α : Type} {p : Program} {c : View} {cur : Memory} {n : Nat}
  {x y : Int} {e : Expr} {ds ps : List Binding} {k : Code} {vs : Stack}
  {args : List Arg} {s : Stmt} {name : String} {nt : Bool}

theorem Run.returnInt (read : Reads p c [ds,ps] e (.num x)) (same : x = y) :
    Run p c [ds,ps] n [] (Returns p c n y e) :=
  Run.done ⟨_,_,rfl,rfl,same ▸ read⟩

theorem Body.finish (body : Body p c args n x s)
    (f : StateAt c cur args.length (env args)) :
    ∃ out, StateAt c out n [] ∧
      To p (.live (.exec s :: .endCall name .int :: barrier nt k) vs cur)
        (.live k (.num x :: vs) out) := by
  cases s <;> try exact False.elim body
  case block ss =>
    simp only [Body] at body
    split at body
    next e last =>
      let tail := Instr.endCall name .int :: barrier nt k
      obtain ⟨mid,_,_,⟨_,_,rfl,rfl,read⟩,g,t⟩ :=
        body _ (.exec (.ret (some e)) :: .leave :: tail) vs f.enter
      refine ⟨_,g.leave.leave,?_⟩
      obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
      simp only [List.dropLast_concat] at t
      refine Arguments.block.trans ?_
      simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
      refine t.trans ((To.ret (read _ _ g)).trans ?_)
      change To p (.live (.leave :: .jump .ret :: tail) (.num x :: vs) mid) _
      refine (To.leave g.noDtor).trans ?_
      refine To.step (u := .live (.leave :: barrier nt k) (.num x :: vs) mid.leave) rfl rfl ?_
      refine (To.leave g.leave.noDtor).trans ?_
      cases nt
      · exact .refl
      · exact Segment.one rfl rfl
    next => contradiction

/-- A contract quantifies over all valid views, parameters, evaluation
    schedules, continuations and operand stacks. The empty environment
    proves all private slots have retired. StateAt.same preserves every
    original block, including the entire allocation behind a subrange. -/
def Contract (p : Program) (name : String) (layout : Layout α)
    (domain : List Int → α → Prop) (cost : Nat → Nat) (result : List Int → α → Int) : Prop :=
  ∀ (c : View) (x : α), domain c.xs x → c.caller.blocks.size + cost c.xs.length ≤ 2^31 →
    ∀ (i : Info) (k : Code) (vs : Stack) (order : List Nat) (stack : Stack),
    gather order stack = ((layout c.base c.xs.length x).map Arg.value,vs) →
    Fits (result c.xs x) ∧ ∃ out, StateAt c out (cost c.xs.length) [] ∧
      To p (.live (.invoke i name order :: k) stack c.caller)
        (.live k (.num (result c.xs x) :: vs) out)

variable {layout : Layout α} {domain : List Int → α → Prop}
  {cost : Nat → Nat} {result : List Int → α → Int}

theorem implement (d : Definition p) (ret : d.fn.result = .int)
    (direct : isVirtual d.key = false)
    (checked : ∀ (c : View) (x : α), domain c.xs x →
      c.caller.blocks.size + cost c.xs.length ≤ 2^31 →
      let actual := layout c.base c.xs.length x
      d.fn.params = actual.map Arg.param ∧
      actual.head?.map (fun a => a.param.id) ≠ some "this" ∧
      actual.length ≤ cost c.xs.length ∧ Fits (result c.xs x) ∧
      Body p c actual (cost c.xs.length) (result c.xs x) d.fn.body) :
    Contract p d.key layout domain cost result := by
  intro c x valid room i k vs order stack gathered
  obtain ⟨params,plain,base,fits,run⟩ := checked c x valid room
  obtain ⟨_,f,entry⟩ := invoke (k := k) (info := i) d _ params ret direct plain c.start
    (by omega) gathered
  obtain ⟨_,g,leave⟩ := run.finish (k := k) (vs := vs) (name := d.key)
    (nt := d.fn.nonThrowing) f
  exact ⟨fits,_,g,entry.trans leave⟩

/-- An explicit finite execution for each argument permutation, with the
    continuation and initial operand stack chosen by the caller. -/
theorem Contract.order (contract : Contract p name layout domain cost result)
    (input : α) (valid : domain c.xs input)
    (room : c.caller.blocks.size + cost c.xs.length ≤ 2^31)
    {exprs : List Expr} {i : Info} {xs : List (Expr × Nat)}
    (reads : List.Forall₂ (fun e v => Eval p e c.caller v c.caller)
      exprs ((layout c.base c.xs.length input).map Arg.value))
    (perm : xs.Perm exprs.zipIdx) :
    Fits (result c.xs input) ∧ ∃ out, StateAt c out (cost c.xs.length) [] ∧
      To p (.live (callCode i name xs ++ k) vs c.caller)
        (.live k (.num (result c.xs input) :: vs) out) := by
  obtain ⟨stack,path,eq⟩ := call_args_order (k := k) (vs := vs) (i := i) (f := name) reads perm
  obtain ⟨fits,_,g,done⟩ := contract c input valid room i k vs _ stack eq
  exact ⟨fits,_,g,path.trans done⟩

private theorem positions {γ : GName} {m : Memory} {a : Addr} {g : Nat} {xs : List Int} :
    heap γ m ∗ slice γ a g xs ⊢
      ⌜∀ j x, xs[j]? = some x → ∃ b, Slot m (advance a j) b g .int .live (.num x)⌝ := by
  apply BIBase.Entails.trans _ pure_forall.mpr
  apply forall_intro
  intro j
  apply BIBase.Entails.trans _ pure_forall.mpr
  apply forall_intro
  intro x
  apply BIBase.Entails.trans _ pure_forall.mpr
  apply forall_intro
  exact fun eq => slice.lookup eq

/-- Obtain the slots from the borrow. For zero elements no slot or
    allocation is needed, including when the pointer is null. -/
theorem Contract.call (contract : Contract p name layout domain cost result)
    (input : α) {xs : List Int} {m : Memory} {a : Addr} {γ : GName} {g : Nat}
    {exprs : List Expr} {i : Info}
    (valid : domain xs input) (room : m.blocks.size + cost xs.length ≤ 2^31)
    (runtime : m.constantFloor = none) (within : a.block < m.blocks.size)
    (range : xs ≠ [] → Range m a xs.length)
    (reads : List.Forall₂ (fun e v => Eval p e m v m)
      exprs ((layout a xs.length input).map Arg.value)) :
    Expression γ p (.call i name exprs) m (slice γ a g xs)
      (fun exit out events => iprop(⌜exit = .value (.num (result xs input)) ∧
        Fits (result xs input) ∧ events = [] ∧ Footprint m out a (cost xs.length) ∧
        (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)⌝ ∗ slice γ a g xs)) := by
  intro k vs
  apply Rule.inspect positions
  intro slots
  have live : ∀ j x, xs[j]? = some x →
      ∃ b g, Slot m (advance a j) b g .int .live (.num x) ∧ b.elements = none := by
    intro j x h
    obtain ⟨b,slot⟩ := slots j x h
    obtain ⟨_,present,_,el,_⟩ := (range (by intro he; simp [he] at h)).allocated
    cases Option.some.inj (Option.some.inj (slot.present.symm.trans present))
    exact ⟨b,_,slot,el⟩
  let c : View := ⟨m,a,xs,runtime,within,live⟩
  intro hist Φ R next
  apply wp_call_args reads
  intro order stack gathered
  obtain ⟨fits,out,f,path⟩ := contract c input valid room i k vs order stack gathered
  apply To.wp path
  have auth : heap γ m ⊢ heap γ out := f.restore
  have resume := next (.value (.num (result xs input))) out []
  simp only [Logic.resume,List.append_nil] at resume
  iintro ⟨W,X,F⟩
  ihave W := auth $$ W
  iapply resume
  iframe
  ipureintro
  exact ⟨trivial,fits,trivial,f.visible,fun j lt => (f.same j lt).symm⟩

macro "cpp_scalar_step" : tactic =>
  `(tactic| first
    | apply Run.close
    | apply Run.returnInt
    | apply Run.done
    | apply Run.block
    | apply Run.sequence
    | apply Run.skip
    | (apply Run.localInt; case plain => rfl)
    | (apply Run.increase
       case hit => cpp_range_hit
       case ty => rfl
       case old => rfl
       case result => rfl)
    | (apply Run.localWrite
       case hit => cpp_range_hit
       case ty => rfl
       case old => rfl)
    | (apply Reads.int; rfl')
    | (apply Reads.localVar
       · cpp_range_hit
       · rfl
       · trivial
       · intro h; cases h)
    | (apply Reads.binary
       case order => rfl
       case flat => rfl
       case scalar => rfl
       case plain => rfl
       case pair => rfl)
    | apply Reads.atIndex
    | apply sub
    | apply add
    | apply less
    | apply equal
    | cpp_range_pure)

macro "cpp_scalar_run" : tactic => `(tactic| repeat' cpp_scalar_step)

macro "cpp_scalar_enter " d:term:arg : tactic =>
  `(tactic| apply Scalar.implement $d (by rfl) (by decide))

macro "cpp_scalar_body" : tactic =>
  `(tactic| refine ⟨rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
    by first | assumption | (unfold Fits; omega), ?_⟩)

macro "cpp_scalar_loop " ann:term:arg start:term:arg : tactic =>
  `(tactic| (
    apply Run.loop $ann $start
    all_goals try rfl))

macro "cpp_scalar_if " path:term:arg : tactic =>
  `(tactic| (
    apply Run.branch $path
    case' guard => cpp_scalar_run
    case' positive => intro; cpp_scalar_run
    case' negative => intro; cpp_scalar_run))

end Theseus.Framework.Buffer.Scalar

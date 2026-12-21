import Theseus.Framework.MutableCall

/-! Extend an indexed array contract at length zero. The ordinary proof
    still applies to nonempty slices. Empty calls take a separate finite
    path with no premise about allocation at the pointer. -/
noncomputable section
namespace Theseus.Framework.Buffer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem Scalar.Run.stopped {p : Program} {c : Scalar.View} {ρ : Env} {used : Nat}
    {test : Expr} {body : Stmt} {ss : List Stmt} {Q : Env → Nat → Prop}
    (check : Scalar.Reads p c ρ test (boolean false))
    (rest : Scalar.Run p c ρ used ss Q) :
    Scalar.Run p c ρ used (.loop test body .skip true :: ss) Q := by
  refine Scalar.Run.prepend ?_ rest
  intro cur f
  refine ⟨cur,?_,f⟩
  intro k vs
  refine To.step (u := .live (loopTest test body .skip ++ k) vs cur) rfl rfl ?_
  exact (check cur used f _ _).trans (To.choose (b := false) rfl)

namespace Mutable
open Theseus.Framework.Buffer.Scalar (View StateAt Arg)

def EmptyBody (p : Program) (c : View) (args : List Arg) (slots : Nat)
    (done : Value → Prop) (ty : Ty) (s : Stmt) : Prop :=
  match ty with
  | .int => ∃ z, Scalar.Body p c args slots z s ∧ Fits z ∧ done (.num z)
  | .void =>
    match s with
    | .block ss =>
      Scalar.Run p c ([] :: Scalar.env args) args.length ss
        (fun ρ t => ∃ ds ps, ρ = [ds,ps] ∧ t = slots) ∧ done .unit
    | _ => False
  | _ => False

variable {p : Program} {fn : String} {layout : Scalar.Layout Int}
    {domain : List Int → Int → Prop} {slots : Nat} {post : Post}
    {args : List Arg} {c : View} {cur : Memory} {k : Code} {vs : Stack}
    {ty : Ty} {s : Stmt} {done : Value → Prop}

theorem EmptyBody.finish (proof : EmptyBody p c args slots done ty s)
    (notMain : fn ≠ "main") (nt : Bool)
    (entry : StateAt c cur args.length (Scalar.env args)) :
    ∃ v out, done v ∧ (v = .unit ∨ ∃ z, v = .num z ∧ Fits z) ∧ StateAt c out slots [] ∧
      To p (.live (.exec s :: .endCall fn ty :: barrier nt k) vs cur)
        (.live k (v :: vs) out) := by
  unfold EmptyBody at proof
  split at proof
  · obtain ⟨z,body,fits,valid⟩ := proof
    obtain ⟨out,h,path⟩ := body.finish (k := k) (vs := vs) (name := fn) (nt := nt) entry
    exact ⟨_,_,valid,.inr ⟨z,rfl,fits⟩,h,path⟩
  · split at proof
    · obtain ⟨run,valid⟩ := proof
      obtain ⟨mid,_,_,⟨_,_,rfl,rfl⟩,f,t⟩ :=
        run cur.enter (.leave :: .endCall fn .void :: barrier nt k) vs entry.enter
      exact ⟨_,_,valid,.inl rfl,f.leave.leave,Arguments.block.trans (t.trans
        ((To.leave f.noDtor).trans (Buffer.leave f.leave notMain nt)))⟩
    · contradiction
  · contradiction

/-- Even an empty invocation pays the full parameter and local cost.
    Every initial block is preserved, including the base if present. -/
def Empty (p : Program) (fn : String) (layout : Scalar.Layout Int)
    (domain : List Int → Int → Prop) (slots : Nat) (post : Post) : Prop :=
  ∀ (c : View) (x : Int), c.xs = [] → domain [] x →
    c.caller.blocks.size + slots ≤ 2^31 →
    ∀ (i : Info) (k : Code) (vs : Stack) (order : List Nat) (stack : Stack),
    gather order stack = ((layout c.base 0 x).map Arg.value,vs) →
    ∃ v out, post [] x [] v ∧ (v = .unit ∨ ∃ z, v = .num z ∧ Fits z) ∧
      StateAt c out slots [] ∧
      To p (.live (.invoke i fn order :: k) stack c.caller) (.live k (v :: vs) out)

theorem emptyOfBody (d : Definition p) (direct : isVirtual d.key = false)
    (notMain : d.key ≠ "main") (result : d.fn.result = .int ∨ d.fn.result = .void)
    (checked : ∀ (c : View) (x : Int), c.xs = [] → domain [] x →
      c.caller.blocks.size + slots ≤ 2^31 →
      let actual := layout c.base 0 x
      d.fn.params = actual.map Arg.param ∧
      actual.head?.map (fun a => a.param.id) ≠ some "this" ∧ actual.length ≤ slots ∧
      EmptyBody p c actual slots (post [] x []) d.fn.result d.fn.body) :
    Empty p d.key layout domain slots post := by
  intro c x zero valid room i k vs order stack gathered
  obtain ⟨params,plain,base,body⟩ := checked c x zero valid room
  obtain ⟨_,entry,path⟩ := invoke (k := k) (info := i) d _ params result direct plain c.start
    (Nat.le_trans (Nat.add_le_add_left base _) room) gathered
  obtain ⟨v,out,ok,ty,f,rest⟩ := body.finish (k := k) (vs := vs) notMain d.fn.nonThrowing entry
  exact ⟨v,out,ok,ty,f,path.trans rest⟩

/-- A nullable contract packs two independent proofs at identical layout,
    cost and result. Its empty component can also be used as a finite path. -/
structure Nullable (p : Program) (fn : String) (layout : Scalar.Layout Int)
    (domain : List Int → Int → Prop) (slots : Nat) (post : Post) : Prop where
  allocated : Contract p fn layout domain slots post
  empty : Empty p fn layout domain slots post

abbrev NullableFor (_ : Contract p fn layout domain slots post) :=
  Nullable p fn layout domain slots post

/-- The caller needs an allocated range only when the list has elements.
    The reserved null block lies within the memory table. -/
theorem Nullable.call (contract : Nullable p fn layout domain slots post)
    (γ : GName) (m : Memory) (a : Addr) (g : Nat) (xs : List Int) (key : Int)
    (i : Info) (exprs : List Expr)
    (reads : List.Forall₂ (fun e v => Eval p e m v m) exprs
      ((layout a xs.length key).map Arg.value))
    (runtime : m.constantFloor = none) (within : a.block < m.blocks.size)
    (range : xs ≠ [] → Range m a xs.length)
    (valid : domain xs key) (room : m.blocks.size + slots ≤ 2^31) :
    Expression γ p (.call i fn exprs) m (slice γ a g xs)
      (fun exit out ev => iprop(∃ ys v, ⌜exit = .value v ∧ post xs key ys v ∧
        (v = .unit ∨ ∃ z, v = .num z ∧ Fits z) ∧ ys.length = xs.length ∧ ev = [] ∧
        Footprint m out a slots ∧ (xs = [] → ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)⌝ ∗ slice γ a g ys)) := by
  by_cases h : xs = []
  · subst xs
    let c : View := ⟨m,a,[],runtime,within,by intro j x hx; simp at hx⟩
    intro k vs hist Φ R next
    apply wp_call_args reads
    intro order stack gathered
    obtain ⟨v,out,ok,ty,f,path⟩ := contract.empty c key rfl valid room i k vs order stack gathered
    apply To.wp path
    have auth : heap γ m ⊢ heap γ out := f.restore
    have resume := next (.value v) out []
    simp only [Logic.resume,List.append_nil] at resume
    iintro ⟨W,X,F⟩
    ihave W := auth $$ W
    iapply resume
    iframe W
    iframe F
    iexists ([] : List Int), v
    iframe X
    ipureintro
    exact ⟨rfl,ok,ty,rfl,trivial,f.visible,fun _ j hj => (f.same j hj).symm⟩
  · intro k vs
    refine (contract.allocated γ m a g xs key i exprs reads (range h) valid room k vs).consequence .rfl ?_
    intro exit out ev
    iintro ⟨%ys,%v,%facts,X⟩
    obtain ⟨ret,spec,ty,len,events,frame⟩ := facts
    iexists ys, v
    iframe X
    ipureintro
    exact ⟨ret,spec,ty,len,events,frame,fun eq => (h eq).elim⟩

end Mutable
end Theseus.Framework.Buffer

import Theseus.Framework.ScalarCall

/-! Check the result range at the trailing return. The final invariant
    and exit test are still available when the range goal is generated. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic Logic.Indexed

def CheckedReturns (p : Program) (c : View) (n : Nat) (answer : Int) (e : Expr)
    (ρ : Env) (t : Nat) : Prop :=
  Returns p c n answer e ρ t ∧ Fits answer

def CheckedBody (p : Program) (c : View) (args : List Arg) (cost : Nat) (answer : Int) :
    Stmt → Prop
  | .block ss =>
    match ss.getLast? with
    | some (.ret (some e)) =>
      Run p c ([] :: env args) args.length ss.dropLast (CheckedReturns p c cost answer e)
    | _ => False
  | _ => False

variable {α : Type} {p : Program} {c : View} {cur : Memory} {n : Nat}
  {x y : Int} {e : Expr} {ds ps : List Binding} {args : List Arg} {s : Stmt}

theorem Run.returnChecked (read : Reads p c [ds,ps] e (.num x)) (same : x = y)
    (fits : Fits x) : Run p c [ds,ps] n [] (CheckedReturns p c n y e) :=
  Run.done ⟨⟨_,_,rfl,rfl,same ▸ read⟩,same ▸ fits⟩

/-- An actual entry frame rules out a vacuous run. Instantiate the checked
    post once for the range fact and forget it uniformly for every continuation. -/
theorem CheckedBody.weaken (body : CheckedBody p c args n x s)
    (f : StateAt c cur args.length (env args)) :
    Fits x ∧ Body p c args n x s := by
  cases s <;> try exact False.elim body
  case block ss =>
    simp only [CheckedBody] at body
    split at body
    next e last =>
      obtain ⟨_,_,_,post,_,_⟩ := body _ [] [] f.enter
      refine ⟨post.2,?_⟩
      simp only [Body,last]
      intro mem k vs state
      obtain ⟨out,ρ,t,ok,frame,path⟩ := body mem k vs state
      exact ⟨out,ρ,t,ok.1,frame,path⟩
    next => contradiction

variable {layout : Layout α} {domain : List Int → α → Prop}
  {cost : Nat → Nat} {result : List Int → α → Int}

theorem implementChecked (d : Definition p) (ret : d.fn.result = .int)
    (direct : isVirtual d.key = false)
    (checked : ∀ (c : View) (x : α), domain c.xs x →
      c.caller.blocks.size + cost c.xs.length ≤ 2^31 →
      let actual := layout c.base c.xs.length x
      d.fn.params = actual.map Arg.param ∧
      actual.head?.map (fun a => a.param.id) ≠ some "this" ∧
      actual.length ≤ cost c.xs.length ∧
      CheckedBody p c actual (cost c.xs.length) (result c.xs x) d.fn.body) :
    Contract p d.key layout domain cost result := by
  intro c x valid room i k vs order stack gathered
  obtain ⟨params,plain,base,run⟩ := checked c x valid room
  obtain ⟨_,f,entry⟩ := invoke (k := k) (info := i) d _ params ret direct plain c.start
    (by omega) gathered
  obtain ⟨fits,body⟩ := run.weaken f
  obtain ⟨_,g,leave⟩ := body.finish (k := k) (vs := vs) (name := d.key)
    (nt := d.fn.nonThrowing) f
  exact ⟨fits,_,g,entry.trans leave⟩

end Theseus.Framework.Buffer.Scalar

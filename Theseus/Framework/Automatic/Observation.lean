import Theseus.Framework.Automatic.Mode
import Theseus.Framework.Order

/-! Pure nullary observations can run inside any registered lexical
context. Their public contract promises a silent read at runtime with
the full caller state and value stack preserved. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Observation (p : Program) (key : String) (x : Int) : Prop where
  read : ∀ {m : Memory} {i : Info}, m.constantFloor = none →
    Eval p (.call i key []) m (.num x) m

variable {p : Program} {key : String} {x : Int} {i : Info} {α : Type}
  {L : Ledger α} {xs : List α} {n : Nat}

@[cpp_operation] theorem Observation.frame (spec : Observation p key x) :
    Expression L p xs n (.call i key []) (.num x) xs 0 := by
  intro m rest γ k vs h _
  refine Rule.lift (exit := .value (.num x)) (out := m) (spec.read h.runtime k vs) ?_
  unfold result
  iintro ⟨W,A⟩
  imodintro
  iframe W A
  ipureintro
  exact ⟨rfl,rfl,h⟩

@[cpp_operation] theorem Observation.silent (spec : Observation p key x) :
    Silent p (.call i key []) (.num x) := fun _ h => spec.read h

theorem Observation.evaluated (d : Definition p) {e : Expr} (direct : isVirtual d.key = false)
    (ps : d.fn.params = []) (ret : d.fn.result = .int) (safe : d.fn.nonThrowing = true)
    (body : d.fn.body = .block [.ret (some e)]) (value : ∀ m, Eval p e m (.num x) m) :
    Observation p d.key x := by
  constructor
  intro m j rt k vs
  have first : To p (.live (.eval (.call j d.key []) :: k) vs m)
      (.live (.invoke j d.key [] :: k) vs m) := by
    apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
    intro u step
    cases step with
    | call => exact .refl
    | callOrder _ order =>
      have mem := mem_permutations_iff.mpr order.1
      change _ ∈ [[]] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact .refl
  have call : To p (.live (.invoke j d.key [] :: k) vs m)
      (.live (.exec d.fn.body :: .endCall d.key .int :: .barrier :: k) vs m.enter) := by
    refine Segment.one ?_ rfl
    change [(dispatch p (.invoke j d.key []) k vs m).2] = _
    have runtime : m.inConstant = false := by simp [Memory.inConstant,rt]
    have free : isMethod p d.key = false := by
      have raw := d.found
      cases h : d.fn with
      | mk _ args _ _ _ =>
        rw [h] at ps raw
        simp only at ps
        subst args
        simp [isMethod,direct,raw]
    have enter : enterFunction p d.key [] k vs m = .ok
        (.live (.exec d.fn.body :: .endCall d.key .int :: .barrier :: k) vs m.enter) := by
      simp [enterFunction,d.found,runtime,ps,safe,ret,
        Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [dispatch,direct,Theseus.invoke,gather,free,d.found,enter,Theseus.checked]
  have read := value m.enter.enter
  rw [body] at call
  refine first.trans (call.trans (Arguments.block.trans ((Arguments.ret read).trans ?_)))
  refine (Arguments.jumpScope rfl).trans ((Order.endCall rfl).trans ?_)
  exact Segment.one rfl rfl

theorem Observation.constant (d : Definition p) (direct : isVirtual d.key = false)
    (ps : d.fn.params = []) (ret : d.fn.result = .int) (safe : d.fn.nonThrowing = true)
    (body : d.fn.body = .block [.ret (some (.lit i x))]) (val : literal i x = .num x) :
    Observation p d.key x := by
  refine evaluated d direct ps ret safe body ?_
  intro m
  rw [← val]
  exact Eval.lit

def vacuum : Ledger Empty where
  valid _ _ := False
  support _ _ := False
  scope _ := {}
  resources _ _ := iprop(emp)
  blank := rfl
  unit _ := rfl
  bound := fun h => h.elim
  present := fun h => h.elim
  preserve := fun h => h.elim

theorem vacuumCleanup {items : List Empty} : Cleanup vacuum p items 0 := by
  intro m rest γ k vs _ sc rt _
  have empty : m.scopes = {} :: rest := sc
  have leave : m.leave = {m with scopes := rest} := by simp [Memory.leave,empty]
  have go : To p (.live (.leave :: k) vs m) (.live k vs {m with scopes := rest}) := by
    rw [← leave]
    exact To.leave (by simp [Memory.actions,Memory.interleaveExits,empty])
  refine Rule.lift (exit := .fall) (out := {m with scopes := rest}) go ?_
  have shift : heap γ m ⊢ heap γ {m with scopes := rest} :=
    heap.transport (fun _ _ h => h) rt
  iintro ⟨W,-⟩
  imodintro
  ihave H := shift $$ W
  iframe H
  ipureintro
  refine ⟨rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ h => ⟨h,?_⟩⟩
  rintro ⟨a,_⟩
  cases a

/-- Register locally for clients whose only interface is an observer. -/
def Observation.alone (_ : Observation p key x) : Provider p Empty :=
  ⟨vacuum,fun _ => 0, vacuumCleanup⟩

end Theseus.Framework.Automatic

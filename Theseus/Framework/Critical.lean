import Theseus.Framework.Operation
import Theseus.Library.Concurrent.Protocol
import Theseus.Library.Queue.ClientArray

/-! Protect one automatic integer with a scoped mutex. The worker gets
the exclusive value fragment and borrows the local by reference. The
allocation ticket remains with main, outside the protected operation. -/
noncomputable section
namespace Theseus.Framework.Scoped
open Logic Logic.Indexed Library.Concurrent Iris Iris.BI
local bi (IProp CppGF)

structure Invocation where
  formal : String
  call : Info
  argument : Info
  deriving Repr

def Invocation.expr (s : Invocation) (name : String) : Expr :=
  .call s.call (refName name) [.var s.argument s.formal]

/-- Ordinary instruction frames begin after lock acquisition. Release
observes the returned value after the worker leaves its private scopes. -/
def Invocation.enter (s : Invocation) (id name : String) (m : Memory) : State :=
  Theseus.checked s.call do
    let u ← bindParam m.enter ⟨s.formal,.int,true⟩ (← m.lookup id)
    return .live [.eval (s.expr name),.leave,.leave] [] u.enter

variable {O : Type}

def worker (id name : String) (atOp : Bool → O → Invocation) : Interface O Int where
  enter t op := (atOp t op).enter id name
  observe _ _ v _ := match v with | .num x => some (x,0) | _ => none

def model (f : Int → Int) (n : Int) : Model O Int Int where
  start := n
  apply _ _ _ x := ((f x,0),f x)
  eligible _ := True
  cost := 0
  finalCost := 0

def site (id : String) : Automatic.Site := ⟨id,({} : Memory).blocks,{},[{}]⟩
def store (id : String) (x : Int) := (site id).install ((site id).liveInt x)

def resources (id : String) : Resources Int where
  shared γ x m := iprop(⌜Fits x ∧ m = store id x⌝ ∗ integer γ (site id).addr 0 x)
  localOwn _ _ _ := iprop(emp)
  frame γ := owner γ (site id).addr.block .auto .int 1

variable {id name : String} {f : Int → Int} {n x : Int} {p : Program} {γ : GName}

theorem exclusive {y : Int} {m u : Memory} :
    (resources id).shared γ x m ∗ (resources id).shared γ y u ⊢ False := by
  simp only [resources]
  iintro ⟨⟨-,X⟩,⟨-,Y⟩⟩
  iapply Indexed.exclusive $$ [$X $Y]

theorem live (id : String) (x : Int) : HasInt (store id x) (site id).addr ((site id).liveInt x) x :=
  ⟨Nat.succ_ne_zero _,rfl,(site id).present _,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem slot (id : String) (x : Int) :
    Slot (store id x) (site id).addr ((site id).liveInt x) 0 .int .live (.num x) :=
  ⟨Nat.succ_ne_zero _,(site id).present _,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩

theorem write (id : String) (x y : Int) :
    putInt (store id x) (site id).addr ((site id).liveInt x) y = store id y := by
  simp [putInt,store,Automatic.Site.install,Automatic.Site.addr,Array.setIfInBounds,
    Array.set_push]
  rfl

/-- Execute one ordinary protected operation from the signed reference
contract. The primitive may be interrupted at any instruction by another
worker's call, return, or a start or join in the scheduler. -/
theorem Invocation.run (s : Invocation) (spec : Operation p name f) (ok : Fits x) :
    To p (s.enter id name (store id x)) (.live [] [.num (f x)] (store id (f x))) := by
  let frame := fun m => (bindRef m s.formal (site id).addr).enter
  have enter : s.enter id name (store id x) =
      .live [.eval (s.expr name),.leave,.leave] [] (frame (store id x)) := by
    have main : (store id x).lookup id = .ok (.loc (site id).addr) := by
      simp [store,site,Automatic.Site.install,Memory.lookup,List.lookup,Pure.pure,Except.pure]
    simp only [Invocation.enter, main, Bind.bind, Except.bind, bind_reference (live id x)]
    rfl
  rw [enter]
  have active := (live id x).bindRef s.formal
  have steps := spec active (active.canonical rfl) ok s.call [.leave,.leave] []
  have after : putInt (frame (store id x)) (site id).addr ((site id).liveInt x) (f x) =
      frame (store id (f x)) := congrArg frame (write id x (f x))
  unfold frame at after
  rw [after] at steps
  have arg : Eval p (.var s.argument s.formal) (frame (store id x))
      (.loc (site id).addr) (frame (store id x)) := Eval.var (lookup_ref ..)
  refine Arguments.call1.trans ((arg _ _).trans (steps.trans ?_))
  exact (Arguments.leave rfl).trans (Arguments.leave rfl)

theorem method (atOp : Bool → O → Invocation) (spec : Operation p name f)
    (closed : ∀ x, Fits x → Fits (f x)) :
    Implements p (worker id name atOp) (model f n) (resources id) := by
  intro γ m x t op old _ _
  simp only [resources,model]
  iintro ⟨W,⟨%h,X⟩,-⟩
  obtain ⟨ok,rfl⟩ := h
  have update : heap γ (store id x) ∗ integer γ (site id).addr 0 x ⊢
      |==> (heap γ (store id (f x)) ∗ integer γ (site id).addr 0 (f x)) := by
    rw [← write id x (f x)]
    exact Indexed.write (slot id x) trivial
  imod update $$ [$W $X] with ⟨W,X⟩
  imodintro
  iexists .num (f x),store id (f x)
  iframe
  ipureintro
  exact ⟨⟨(atOp t op).run spec ok,rfl,Nat.le_refl _⟩,closed x ok,rfl⟩

end Theseus.Framework.Scoped

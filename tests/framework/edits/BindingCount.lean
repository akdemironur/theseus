import BindingRead
import ReceiptProfiles
import ReuseCount
import Theseus.Framework.ProofRecall

/-! The plan reads the retained leaves. The new gate also reads the
    declaration before the loop and checks the enclosing scopes. The
    hit statement remains a parameter until the local proof of assignment. -/
namespace Count.Replay.Bound
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed
open Theseus.Framework.Revalidate
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def request : BindingRead.Request := ⟨selected.key,9,[[0,0]]⟩
def expected : BindingRead.View := ⟨selected.fn.params,selected.signature,[hits]⟩
theorem before : BindingRead.read Pair.a request = some expected := rfl

def frame (x : Param) (init control : Expr) (other tail : Stmt) : Stmt :=
  .block [.seq [.decl x init],.loop control
    (.block [.branch compareExpr other miss,.eval stepExpr]) .skip true,tail]

/-- The outline pins the enclosing constructors. It does not supply
    the local binder, the hit proof, or the meaning of the whole loop. -/
def Outline (p : Program) (other : Stmt) : Prop :=
  ∃ x init control tail, p.funcs[9]?.map Func.body = some (frame x init control other tail)

structure Current (a : Args) (p : Program) (other : Stmt) : Prop where
  same : BindingRead.read p request = BindingRead.read Pair.a request
  actual : (world a p).substitution = BindingRead.substitution p request
  leaves : plan.capture (world a p) = (prior a).inputs
  outline : Outline p other

variable {a : Args} {p : Program} {other : Stmt}

theorem Current.valid (h : Current a p other) : Plan.Matches (world a p) (prior a) :=
  BindingRead.matches before h.same rfl h.actual rfl h.leaves

/-- Recover the complete local declaration in the enclosing scope from
    the ordered binder read, including the reference bit. -/
theorem Current.enclosing (h : Current a p other) {d : Definition p}
    (slot : p.funcs[9]? = some d.fn) :
    ∃ init control tail, d.fn.body = frame hits init control other tail := by
  obtain ⟨found,_,atPos,_,_,_,atLoc,_⟩ := BindingRead.sound (h.same.trans before)
  have sameFn := Option.some.inj (atPos.symm.trans slot)
  obtain ⟨x,init,control,tail,eq⟩ := h.outline
  rw [slot] at eq
  have body : d.fn.body = frame x init control other tail := Option.some.inj eq
  rw [sameFn,body] at atLoc
  have localEq : [some x] = [some hits] := atLoc
  obtain rfl := Option.some.inj (List.cons.inj localEq).1
  exact ⟨init,control,tail,body⟩

theorem current (a : Args) : Current a Pair.editA replacement :=
  ⟨rfl,rfl,rfl,_,_,_,_,rfl⟩

theorem editedShape (h : Current a Pair.editA replacement) :
    edited = .block [.branch compareExpr replacement miss,.eval stepExpr] := by
  obtain ⟨_,_,_,body⟩ := h.enclosing (d := Pair.Edits.newCount) rfl
  unfold edited
  rw [body]
  rfl

def tape := cpp_receipt% "count.json"

theorem exchanged (a : Args) (ready : Ready a) :
    plan.readBack (plan.capture (world a Pair.editA)) tape.ordinals =
      some (plan.resolve (world a Pair.editA),[]) ∧
    Iteration a Pair.editA edited ∧
    plan.resolve (world a Pair.editA) = (prior a).answer := by
  have old : Plan.Checked law (world a Pair.a) (prior a) :=
    cpp_reopen% "count.dag.json" a
  have now := current a
  have accepted : Plan.Accepted ReceiptCases.count (prior a) tape := ⟨by decide,rfl,⟨rfl⟩⟩
  obtain ⟨ran,agrees,_,restored⟩ := old.exchange now.valid accepted ready
  have after : Miss a (prior a).answer := restored
  refine ⟨ran,?_,agrees⟩
  rw [editedShape now]
  by_cases eq : a.x = a.y
  · simp only [Iteration,eq,↓reduceIte,true_and]
    have cursor := ready.cursor.afterCount ready.count
    refine ⟨?_,cursor.progress ready.more,ready.count.updated.afterMove a.c a.i,
      ready.bounds.found ready.more,ready.count.hitFrame ready.cursor⟩
    refine sequence (mid := increased a.m a.s a.n a.b) ?_ (cursor.enter.advance ready.more)
    refine choose (ready.input.enter.compare
      (ready.cursor.enter.read ready.more ready.input.enter)) (yes eq) ?_
    let c := ready.count.enter.enter
    exact scopeOne (c.assign (ready.bounds.safe ready.more)
      c.target c.read Eval.lit rfl (fun _ _ => rfl))
  · simp only [Iteration,eq,↓reduceIte,false_and,false_or]
    exact ⟨after.branch eq _ replacement,after.progress,after.count,after.bound,after.changes⟩

/-- Two structural controls on the imported program. These alter only
    one field or constructor and claim no C++ reachability. -/
def refChange := {Pair.editA with funcs := Pair.editA.funcs.modify 9 fun f =>
  match f.body with
  | .block (.seq [.decl x e] :: rest) =>
    {f with body := .block (.seq [.decl {x with isRef := !x.isRef} e] :: rest)}
  | _ => f}

def scopeChange := {Pair.editA with funcs := Pair.editA.funcs.modify 9 fun f =>
  match f.body with
  | .block [init,.loop c (.block ss) next flag,tail] =>
    {f with body := .block [init,.loop c (.seq ss) next flag,tail]}
  | _ => f}

theorem refRejected (a : Args) :
    Plan.Matches (world a refChange) (prior a) ∧
    BindingRead.substitution refChange request = (prior a).substitution ∧
    Outline refChange replacement ∧ ¬ Current a refChange replacement := by
  refine ⟨⟨fixed _ _,rfl,rfl,rfl⟩,rfl,⟨_,_,_,_,rfl⟩,fun h => ?_⟩
  have bad : some [true] = some [false] :=
    congrArg (Option.map fun (v : BindingRead.View) => v.locals.map Param.isRef) h.same
  contradiction

theorem scopeRejected (a : Args) :
    Plan.Matches (world a scopeChange) (prior a) ∧
    BindingRead.read scopeChange request = BindingRead.read Pair.a request ∧
    ¬ Current a scopeChange replacement := by
  refine ⟨⟨fixed _ _,rfl,rfl,rfl⟩,rfl,fun h => ?_⟩
  obtain ⟨x,init,c,tail,eq⟩ := h.outline
  have bad := congrArg (Option.map fun b =>
    (Occurrence.Node.stmt b).atPath [1,1]) eq
  cases bad

#print axioms before
#print axioms Current.valid
#print axioms Current.enclosing
#print axioms current
#print axioms editedShape
#print axioms exchanged
#print axioms refRejected
#print axioms scopeRejected

end Count.Replay.Bound

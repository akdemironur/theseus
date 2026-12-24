import Theseus.Framework.Cleanup
import Theseus.Logic.Scalar
import Theseus.Logic.Specs
import Theseus.Framework.ScalarFrame

/-! Resume a caller at a checked source block, or suspend a scope
before an opaque destructor contract. Keep all value and control
continuations explicit at each machine boundary. -/
namespace Theseus.Framework
open Logic Logic.Source
variable {p : Program} {i : Info} {m mid out : Memory} {vs : Stack} {k rest : Code}
  {args stack : Stack} {order : List Nat} {ss : List Stmt} {v : Value} {e : Expr}
  {xs ys : List (String × Value)} {u : Word} {ex : ExceptionObject} {n : Int} {a : Addr}

theorem Definition.enterBlock (d : Definition p) (shape : d.fn.body = .block ss)
    (free : isMethod p d.key = false) (direct : isVirtual d.key = false)
    (gathered : gather order stack = (args,vs))
    (entry : enterFunction p d.key args k vs m = .ok
      (.live (.exec d.fn.body :: .endCall d.key d.fn.result :: barrier d.fn.nonThrowing k) vs out)) :
    To p (.live (.invoke i d.key order :: k) stack m)
      (.live (ss.map Instr.exec ++ .leave :: .endCall d.key d.fn.result ::
        barrier d.fn.nonThrowing k) vs out.enter) := by
  refine To.step (u := .live (.exec d.fn.body :: .endCall d.key d.fn.result ::
    barrier d.fn.nonThrowing k) vs out) ?_ rfl ?_
  · change [(dispatch p (.invoke i d.key order) k stack m).2] = _
    simp [dispatch,direct,invoke,gathered,free,d.found,entry,Theseus.checked]
  · rw [shape]
    exact Arguments.block

structure CallLocal where
  id : String
  info : Info
  key : String
  arg : Expr

def callLocal (s : Stmt) : Except (List String) CallLocal :=
  match s with
  | .seq [.decl ⟨id,.int,false⟩ (.call i key [arg])] => .ok ⟨id,i,key,arg⟩
  | _ => .error ["expected int local initialized by a unary call"]

def CallLocal.target (site : CallLocal) : Param := ⟨site.id,.int,false⟩
def CallLocal.source (site : CallLocal) : Stmt :=
  .seq [.decl site.target (.call site.info site.key [site.arg])]

open Iris Iris.BI
local bi (IProp CppGF)

/-- Reserve the result and apply an opaque reference contract. The returned
value is on the stack. The slot remains reserved until initialization. -/
theorem CallLocal.effect {γ : GName} {g : Nat} {b : Block} {z : Int} {slot : Addr}
    (site : CallLocal) (body : RefEffect p site.key n z)
    (reserve : m.reserveLocal site.target = .ok (mid,slot)) (kept : Preserves m mid Addr.null)
    (argument : Eval p site.arg mid (.loc a) mid) (live : HasInt mid a b n) :
    Action γ p (.live (.exec site.source :: k) vs m) m (point γ a g n)
      (.initLocal site.info site.target slot :: k) vs (.value (.num z))
      (putInt mid a b z) [] (point γ a g z) := by
  let tail := Instr.initLocal site.info site.target slot :: k
  have enter : Action γ p (.live (.exec site.source :: k) vs m) m (point γ a g n)
      (.invoke site.info site.key [0] :: tail) (.loc a :: vs) .fall mid [] (point γ a g n) := by
    refine Action.lift (Arguments.seq.trans ((Arguments.declCall reserve).trans
      (Arguments.call1.trans (argument _ _)))) ?_
    iintro ⟨W,X⟩
    ihave W := keepWorld kept $$ W
    imodintro
    iframe
  refine enter.bind (v := []) ?_
  refine Triple.consequence (body γ site.info tail vs mid a g) .rfl ?_
  intro exit mem word
  unfold intPost
  iintro ⟨%post,X⟩
  obtain ⟨rfl,⟨block,ok,rfl⟩,rfl⟩ := post
  cases ok.unique live
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

/-- Stop at the first still-abstract destructor, leaving expiry pending. -/
def pendingCode (ys : List (String × Value)) (k : Code) :=
  ys.map (fun (d,obj) => Instr.destroy d obj) ++ .expire :: k

theorem Drain.until (h : Drain p xs m out u) (order : m.actions = xs ++ ys) :
    Segment p (.live (.leave :: k) vs m) (.live (pendingCode ys k) vs out) u := by
  refine (Segment.one (t := .live (cleanupCode m ++ k) vs m) rfl (show _ = [] from rfl)).trans ?_
  rw [cleanupCode, order,List.map_append,List.append_assoc,List.append_assoc]
  exact h.run

theorem Drain.untilJump (h : Drain p xs m out u) (order : m.actions = xs ++ ys)
    (next : unwind .ret k = .leave :: rest) :
    Segment p (.live (.jump .ret :: k) vs m) (.live (pendingCode ys rest) vs out) u := by
  refine (Segment.one ?_ (show _ = [] from rfl)).trans (h.until order)
  change [State.live (unwind .ret k) vs m] = _
  rw [next]

theorem Drain.untilRaise (h : Drain p xs m out u) (order : m.actions = xs ++ ys)
    (next : nextUnwind ex k = .cleanup [.leave] rest) :
    Segment p (.live (.propagate ex :: k) vs m)
      (.live (pendingCode ys (.propagate ex :: rest)) vs out) u := by
  refine (Segment.one ?_ (show _ = [] from rfl)).trans (h.until order)
  change [(dispatch p (.propagate ex) k vs m).2] = _
  simp [dispatch,next]

theorem branch {yes no : Stmt} {P : Prop} [Decidable P] {t : State}
    (test : Test p (Access m) e P)
    (left : P → To p (.live (.exec yes :: k) vs m) t)
    (right : ¬P → To p (.live (.exec no :: k) vs m) t) :
    To p (.live (.exec (.branch e yes no) :: k) vs m) t := by
  let choice := Instr.choose e.info [.exec yes] [.exec no]
  refine To.step (u := .live (.eval e :: choice :: k) vs m) rfl rfl ?_
  refine (test m (fun _ _ h => h) inferInstance _ _).trans ?_
  by_cases h : P
  · rw [decide_eq_true h]
    exact (To.choose (b := true) rfl).trans (left h)
  · rw [decide_eq_false h]
    exact (To.choose (b := false) rfl).trans (right h)

/-- A braced scalar throw leaves the inner scope while propagating.
Use the actual allocation and cleanup search before resuming. -/
theorem throwBlock (read : Eval p e m.enter (.num n) m.enter)
    (ty : e.info.ty = .int) (runtime : m.enter.inConstant = false)
    (alloc : m.enter.newException .int (.num n) = .ok (out,v))
    (safe : escapesCleanup ⟨.int,v⟩ (.drop :: .leave :: k) = false)
    (empty : out.actions = []) :
    To p (.live (.exec (.block [.eval (.raise i (some e))]) :: k) vs m)
      (.live (.propagate ⟨.int,v⟩ :: k) vs out.leave) := by
  refine Arguments.block.trans (To.step rfl rfl ?_)
  exact (To.raiseInt read ty runtime alloc safe).trans (Arguments.propagate rfl empty)

end Theseus.Framework

import Theseus.Framework.StackExtension
import Theseus.Library.Padding
import Theseus.Logic.MethodArgument
import Theseus.Library.Comparison

/-! Direct calls in a branch. Only the member rule can pin the receiver
as the first operand. The branch test itself uses the machine rule
covering both operand orders and unspecified pointer comparisons. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

variable {p : Program} {name cls key id : String} {f : Extension} {m mid out : Memory}
  {a other : Addr} {arg : Arg} {e obj : Expr} {i j k l : Info} {b c : Block}
  {v w : Value} {n count : Nat}

theorem FramedEffect.atReceiver {code : Code} {vs : Stack}
    (call : FramedEffect p name a [] m out v n) (f : Extension)
    (receiver : Eval p obj (f.apply m) (.ptr a) (f.apply m))
    (phase : dispatchPhase (f.apply m) (.loc a) code = .loc a)
    (room : m.blocks.size + f.cost + n ≤ 2^31) :
    To p (.live (.eval (.call i name [obj]) :: code) vs (f.apply m))
      (.live code (v :: vs) (padded (f.apply out) n)) :=
  Arguments.call1.trans ((receiver _ _).trans (call.run f rfl phase (by rwa [f.size])))

structure Nested (p : Program) (f : Extension) (e : Expr) (m out : Memory) (v : Value) (n : Nat) : Prop where
  size : out.blocks.size = m.blocks.size
  run : ∀ code vs, Object.Ordinary code →
    To p (.live (.eval e :: code) vs (f.apply m)) (.live code (v :: vs) (padded (f.apply out) n))

theorem Nested.call (body : FramedEffect p name a [] m out v n)
    (receiver : Eval p obj (f.apply m) (.ptr a) (f.apply m))
    (room : m.blocks.size + f.cost + n ≤ 2^31) :
    Nested p f (.call i name [obj]) m out v n :=
  ⟨body.size,fun _ _ ordinary => body.atReceiver f receiver (ordinary _ _) room⟩

theorem Nested.unary (body : FramedEffect p name a [w] mid out v n)
    (method : isMethod p name = true)
    (receiver : Eval p obj (f.apply m) (.ptr a) (f.apply m))
    (operand : Nested p f e m mid w count)
    (room : m.blocks.size + f.cost + count + n ≤ 2^31) :
    Nested p f (.call i name [obj,e]) m out v (count+n) := by
  refine ⟨body.size.trans operand.size,?_⟩
  intro code vs ordinary
  refine (Arguments.member method).trans ((receiver _ _).trans ?_)
  refine (operand.run (.invoke i name [0,1] :: code) (.ptr a :: vs) (fun _ _ => ordinary _ _)).trans ?_
  rw [← padded_add]
  let after := f.thenDo (.holes count)
  exact body.run after rfl (ordinary _ _) (by rw [after.size,operand.size]; simpa [after,Extension.thenDo,
    Extension.holes,Nat.add_assoc] using room)

theorem methodKey (d : Definition p)
    (shape : (d.fn.params.head?.map Param.id) = some "this") : isMethod p d.key = true := by
  cases hh : d.fn.params with
  | nil => simp [hh] at shape
  | cons a rest =>
    have id : a.id = "this" := by simpa [hh] using shape
    simp [isMethod,d.found]
    right
    generalize d.fn = fn at hh ⊢
    cases fn
    cases hh
    simpa using id

theorem address {x : String} (o : Direct m a b cls) (lookup : m.lookup x = .ok (.loc a))
    (ty : i.ty = .ptr (.record cls)) :
    Eval p (.unary i "&" false (.var j x)) m (.ptr a) m := by
  cases i
  cases ty
  exact Object.addressOf (Eval.var lookup) o.address

theorem thisValue {k : Info} (o : Direct m a b cls) (ok : arg.distinct) (n : Nat) :
    Eval p (.unary i "*" false (.cast j "LValueToRValue" (.var k "this")))
      (padded (body cls a arg m) n) (.loc a) (padded (body cls a arg m) n) := by
  have lt := (Array.getElem?_eq_some_iff.mp o.present).choose
  have h := (Extension.holes n).direct (o.inside (arg := arg))
  exact Eval.dereference (readThis ok (by omega) o.runtime) h.designate

def alternatives (p : Program) (m : Memory) (i : Info) (l r : Expr) (k : Code) (vs : Stack) :=
  CoreLife.outgoing p (.live (.eval (.binary i "!=" l r) :: k) vs m)

def comparisons (m : Memory) (i : Info) (l r : Expr) (k : Code) (vs : Stack) : List State :=
  [.live (.eval l :: .eval r :: .binary i "!=" false :: k) vs m,
   .live (.eval r :: .eval l :: .binary i "!=" true :: k) vs m]

def Both (p : Program) (m : Memory) (i : Info) (l r : Expr) :=
  alternatives p m i l r = comparisons m i l r

theorem Both.outgoing {r : Expr} (plan : Both p m i e r) (k : Code) (vs : Stack) :
    alternatives p m i e r k vs = comparisons m i e r k vs :=
  congrFun (congrFun plan k) vs

theorem roots {x y : Nat} {info : Info} (left : Direct m ⟨x,0⟩ b cls) (right : Direct m ⟨y,0⟩ c cls)
    (rootL : b.position = none) (rootR : c.position = none)
    (free : id ≠ "this") (result : i.ty = .bool) (ty : l.ty = .ptr (.record cls))
    (plan : Both p (body cls ⟨x,0⟩ (.record id cls ⟨y,0⟩) m) i
      (.cast j "LValueToRValue" (.var k "this")) (.unary l "&" false (.var info id))) :
    let ctx := body cls ⟨x,0⟩ (.record id cls ⟨y,0⟩) m
    Eval p (.binary i "!=" (.cast j "LValueToRValue" (.var k "this"))
      (.unary l "&" false (.var info id))) ctx (boolean (x != y)) ctx := by
  intro ctx
  let arg := Arg.record id cls ⟨y,0⟩
  have L : Direct ctx ⟨x,0⟩ b cls := left.inside
  have R : Direct ctx ⟨y,0⟩ c cls :=
    right.transport (Library.Method.prior (Array.getElem?_eq_some_iff.mp right.present).choose)
      (Library.Method.runtime right.runtime)
  have a : Library.Root ctx x (.record cls) := ⟨_,L.present,rootL,L.derived,L.ty,L.bound⟩
  have b' : Library.Root ctx y (.record cls) := ⟨_,R.present,rootR,R.derived,R.ty,R.bound⟩
  have lt := (Array.getElem?_eq_some_iff.mp left.present).choose
  obtain ⟨_,get,read⟩ := Library.Method.receiver (arg := arg) (cls := cls) (a := ⟨x,0⟩) (m := m)
    free (by omega)
  exact a.eval_ne b' result plan.outgoing (Eval.cast (Eval.var get) (by decide) read)
    (address R Library.Method.record ty)

end Theseus.Framework

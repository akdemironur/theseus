import Theseus.Framework.RangeFrame
import Theseus.Framework.Select
import Theseus.Logic.ReturnRules

/-! Entry for ordinary free functions with scalar by-value parameters.
    Parameter order determines the slot. Lexical lookup sees the last
    allocated binding first. Even the empty list introduces a scope. -/
namespace Theseus.Framework.Buffer

def barrier (nonThrowing : Bool) (k : Code) := if nonThrowing then Instr.barrier :: k else k

namespace Scalar
open Logic Logic.Indexed

inductive Arg where
  | ptr (id : String) (a : Addr)
  | int (id : String) (x : Int)

def Arg.param : Arg → Param
  | .ptr id _ => ⟨id,.ptr .int,false⟩
  | .int id _ => ⟨id,.int,false⟩

def Arg.value : Arg → Value
  | .ptr _ a => .ptr a
  | .int _ x => .num x

def Arg.binding (x : Arg) (n : Nat) : Binding :=
  ⟨x.param.id,n,x.param.ty,some x.value,true⟩

def bindings (n : Nat) (ds : List Binding) : List Arg → List Binding
  | [] => ds
  | x :: xs => bindings (n+1) (x.binding n :: ds) xs

def env (args : List Arg) : Env := [bindings 0 [] args]

variable {p : Program} {m cur : Memory} {a : Addr} {n : Nat} {ds : List Binding}

theorem bindOne (x : Arg) (f : Frame m m cur a n [ds]) (room : m.blocks.size + n < 2^31) :
    bindParam cur x.param x.value = .ok (grow m cur [x.binding n :: ds] (x.binding n)) := by
  have bound : ¬ m.blocks.size + n ≥ 2^31 := Nat.not_le.mpr room
  cases x <;>
    simp [Arg.param,Arg.value,bindParam,Memory.bind,Memory.reserve,f.size,bound,f.scopes,
      Bind.bind,Except.bind,Pure.pure,Except.pure] <;> rfl

theorem bindAll (args : List Arg) (f : Frame m m cur a n [ds])
    (room : m.blocks.size + n + args.length ≤ 2^31) :
    ∃ out, Frame m m out a (n + args.length) [bindings n ds args] ∧
      ((args.map Arg.param).zip (args.map Arg.value)).foldlM
        (fun mem (param,v) => bindParam mem param v) cur = .ok out := by
  induction args generalizing cur n ds with
  | nil => exact ⟨_,f,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨out,frame,called⟩ := ih (f.allocate (d := x.binding n) rfl) (by omega)
    refine ⟨out,?_,?_⟩
    · rwa [List.length_cons,bindings,show n + (xs.length + 1) = n + 1 + xs.length by omega]
    · simp only [List.map_cons,List.zip_cons_cons,List.foldlM_cons,bindOne x f (by omega),
        Bind.bind,Except.bind]
      exact called

/-- Once binding succeeds, dispatch does not depend on the return type. -/
theorem enterBound {k : Code} {vs : Stack} {out : Memory}
    (d : Definition p) (args : List Arg) (ps : d.fn.params = args.map Arg.param)
    (direct : isVirtual d.key = false)
    (plain : args.head?.map (fun x => x.param.id) ≠ some "this")
    (runtime : m.constantFloor = none)
    (called : ((args.map Arg.param).zip (args.map Arg.value)).foldlM
      (fun mem (param,v) => bindParam mem param v) m.enter = .ok out)
    {info : Info} {order : List Nat} {stack : Stack}
    (gathered : gather order stack = (args.map Arg.value,vs)) :
    To p (.live (.invoke info d.key order :: k) stack m)
      (.live (.exec d.fn.body :: .endCall d.key d.fn.result :: barrier d.fn.nonThrowing k) vs out) := by
  refine Segment.one ?_ rfl
  have free : isMethod p d.key = false := by
    simp only [isMethod,direct,d.found]
    cases hd : d.fn
    rw [hd] at ps
    simp only at ps
    subst_vars
    cases args with
    | nil => rfl
    | cons x xs =>
      have hx : x.param.id ≠ "this" := fun h => plain (congrArg some h)
      simp [hx]
  have ordinary : m.inConstant = false := by simp [Memory.inConstant,runtime]
  change [(dispatch p (.invoke info d.key order) k stack m).2] = _
  simp only [dispatch,direct,Bool.false_eq_true,ite_false,Theseus.invoke,gathered,free]
  cases args with
  | nil =>
    change Except.ok m.enter = Except.ok out at called
    cases called
    simp [enterFunction,d.found,ordinary,ps,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  | cons x xs =>
    have hx : x.param.id ≠ "this" := fun h => plain (congrArg some h)
    simp only [List.map_cons,List.zip_cons_cons,List.foldlM_cons,Bind.bind,Except.bind] at called
    simp [enterFunction,d.found,ordinary,ps,hx,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [called]
    rfl

theorem invoke {ty : Ty} {k : Code} {vs : Stack}
    (d : Definition p) (args : List Arg) (ps : d.fn.params = args.map Arg.param)
    (result : d.fn.result = ty) (direct : isVirtual d.key = false)
    (plain : args.head?.map (fun x => x.param.id) ≠ some "this")
    (start : Frame m m m a 0 []) (room : m.blocks.size + args.length ≤ 2^31)
    {info : Info} {order : List Nat} {stack : Stack}
    (gathered : gather order stack = (args.map Arg.value,vs)) :
    ∃ cur, Frame m m cur a args.length (env args) ∧
      To p (.live (.invoke info d.key order :: k) stack m)
        (.live (.exec d.fn.body :: .endCall d.key ty :: barrier d.fn.nonThrowing k) vs cur) := by
  obtain ⟨out,frame,called⟩ := bindAll args start.enter room
  rw [Nat.zero_add] at frame
  rw [← result]
  exact ⟨out,frame,enterBound d args ps direct plain start.runtime called gathered⟩

end Scalar

open Logic
variable {p : Program} {m store cur : Memory} {a : Addr} {n : Nat} {vs : Stack} {k : Code}

/-- Both forms of return retire the parameters and remove a possible barrier. -/
theorem Frame.popCall {ds : List Binding} (f : Frame m store cur a n [ds])
    (nt : Bool) :
    To p (.live (.leave :: barrier nt k) vs cur) (.live k vs cur.leave) := by
  apply Segment.trans (To.leave f.noDtor) (w := [])
  cases nt
  · exact .refl
  · exact Segment.one rfl rfl

/-- Retire the body and parameter scopes after the return expression.
    That expression may itself have allocated and retired private slots. -/
theorem Frame.returnTo {ds ps : List Binding} (f : Frame m store cur a n [ds,ps])
    {name : String} {ty : Ty} {nt : Bool} :
    To p (.live (.jump .ret :: .leave :: .endCall name ty :: barrier nt k) vs cur)
      (.live k vs cur.leave.leave) :=
  (Arguments.jumpScope f.noDtor).trans (To.step rfl rfl (f.leave.popCall nt))

end Theseus.Framework.Buffer

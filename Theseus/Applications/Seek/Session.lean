import Theseus.Applications.Seek.Fields
import Theseus.Library.Search.CursorState

/-! Both algorithms take two references. Binding either argument adds
only a name. Return therefore pops an empty parameter frame after the
two local iterators have been cleaned up. -/
namespace Theseus.Applications.Seek
open Library Library.Search
open Logic Logic.Indexed

variable [labels : Labels]
variable {d : Template} {w : Window d} {p : Program} {m : Memory} {n : Names}
  {mode : Mode} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  {j count : Nat} {v : Value}

def params (w : Window d) (n : Names) (m : Memory) : Memory :=
  ⟨m.blocks,{names := [(n.range,w.range),(n.values,w.base)]} :: m.scopes⟩

def localFrame (w : Window d) (n : Names) (m : Memory)
    (bs : Array (Option Block)) (sc : Scope) : Memory :=
  ⟨bs,sc :: (params w n m).scopes⟩

omit labels in
theorem bindings (h : n.Fresh) (site : Scope) (bs : Array (Option Block))
    (clear : site.names.lookup n.values = none) (apart : site.names.lookup n.range = none) :
    Bound w n (localFrame w n m bs site) := by
  have neq : n.values ≠ n.range :=
    fun eq => (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  constructor <;>
    simp [localFrame,params,Memory.lookup,List.findSome?,clear,apart,List.lookup,
      beq_eq_false_iff_ne.mpr neq] <;> rfl

def tail (d : Template) (n : Names) (mode : Mode) (k : Code) : Code :=
  .exec (Source.ret (Marked.resultExpr d n mode)) :: .leave :: .endCall (d.fn mode) .uint :: k

def entry (d : Template) (n : Names) (mode : Mode) (k : Code) : Code :=
  .exec (Marked.init d n mode) :: .exec (Marked.finish d n mode) ::
    .exec (.loop (Marked.test d n mode) (Marked.loopBody d n mode) .skip true) ::
    tail d n mode k

abbrev testCode (d : Template) (n : Names) (mode : Mode) : Code :=
  loopTest (Marked.test d n mode) (Marked.loopBody d n mode) .skip

theorem launch (inputs : Inputs w m) (fresh : n.Fresh)
    (code : p.funcs.find? (·.name == d.fn mode) = some (Marked.algorithm d n mode))
    (hd : gather order stack = ([.loc w.base,.loc w.range],vs)) :
    To p (.live (.invoke i (d.fn mode) order :: k) stack m)
      (.live (entry d n mode k) vs (params w n m).enter) := by
  let once : Memory := ⟨m.blocks,{names := [(n.values,w.base)]} :: m.scopes⟩
  have hm : isMethod p (d.fn mode) = false := by
    simp [isMethod,d.fn_direct,code,Marked.algorithm,Source.algorithm,Framework.Sites.function,fresh.free]
  have runtime : m.inConstant = false := by simp [Memory.inConstant,inputs.data.runtime]
  obtain ⟨_,elem,_⟩ := inputs.element
  have first : bindParam m.enter ⟨n.values,d.array,true⟩ (.loc w.base) = .ok once := by
    have live : m.enter.element w.base = _ := elem
    simp [bindParam,Memory.bind,live,Bind.bind,Except.bind]
    rfl
  obtain ⟨b,obj,_⟩ := inputs.record
  have second : bindParam once ⟨n.range,d.rangeTy,true⟩ (.loc w.range) = .ok (params w n m) := by
    have live : once.element w.range = .ok b := obj.element
    simp [bindParam,Memory.bind,live,Bind.bind,Except.bind]
    rfl
  refine To.step (u := .live (.exec (Marked.algorithm d n mode).body ::
    .endCall (d.fn mode) .uint :: k) vs (params w n m)) ?_ rfl ?_
  · change [(dispatch p (.invoke i (d.fn mode) order) k stack m).2] = _
    simp only [dispatch,d.fn_direct,Bool.false_eq_true,ite_false,invoke,hd,hm]
    simp [enterFunction,code,Marked.algorithm,Source.algorithm,Framework.Sites.function,runtime,fresh.free,List.foldlM,first,second,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  exact Arguments.block

omit labels in
theorem finish_call :
    To p (.live (.jump .ret :: .endCall (d.fn mode) .uint :: k) (v::vs)
        (Method.padded (params w n m) count))
      (.live k (v::vs) (Method.padded m count)) := by
  refine To.step (u := .live (.leave :: k) (v::vs) (Method.padded (params w n m) count))
    rfl rfl ?_
  exact Arguments.leave rfl

theorem return_value {xs : List Int} (bound : Bound w n m) (suffix : Suffix w m j xs)
    (read : Eval p (resultPtr d n mode) m (.ptr (w.owner.addr j)) m) :
    To p (.live (tail d n mode k) vs m)
      (.live (.leave :: .jump .ret :: .endCall (d.fn mode) .uint :: k) (.num j::vs) m) := by
  refine (Arguments.ret (bound.result suffix.toInputs suffix.span.firstValid.bound read)).trans ?_
  exact Segment.one rfl rfl

end Theseus.Applications.Seek

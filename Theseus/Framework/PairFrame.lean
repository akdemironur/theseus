import Theseus.Library.Method

/-! A receiver and two by-value arguments occupy three consecutive
    slots. Local and heap constructors share the same calling convention. -/
namespace Theseus.Framework
open Library Logic

theorem Pair.retireThree {m : Memory} {scope : Scope} {t u r : Ty} {x y z : Value}
    (owned : scope.owned = [m.blocks.size+2,m.blocks.size+1,m.blocks.size]) :
    (Memory.mk (((m.blocks.push (some (Method.param t x))).push
      (some (Method.param u y))).push (some (Method.param r z))) (scope :: m.scopes)).leave =
      Method.padded m 3 := by
  let before := Memory.mk (((m.blocks.push (some (Method.param t x))).push
    (some (Method.param u y))).push (some (Method.param r z))) m.scopes
  simp only [Memory.leave,owned,List.foldl_cons,List.foldl_nil]
  change Method.release (Method.release (Method.release before (m.blocks.size+2))
    (m.blocks.size+1)) m.blocks.size = _
  rw [Method.release_param (m := before) (j := m.blocks.size+2) (t := r) (v := z)
    (by simp only [before,Array.getElem?_push,Array.size_push]; rfl)]
  rw [Method.release_param (j := m.blocks.size+1) (t := u) (v := y)
    (by simp (disch := omega) [before,Array.getElem?_push,Array.getElem?_setIfInBounds_ne])]
  rw [Method.release_param (j := m.blocks.size) (t := t) (v := x)
    (by simp (disch := omega) [before,Array.getElem?_push,Array.getElem?_setIfInBounds_ne]; omega)]
  simp (disch := omega) [Method.padded,Object.holes,before,Array.setIfInBounds,
    Array.set_push,Nat.add_assoc]

namespace RecordPair
open Library.Method Logic.Indexed

structure Parameters where
  cls : String
  root : Addr
  first : Param
  x : Value
  second : Param
  y : Value

def params (a : Parameters) :=
  [⟨"this",.ptr (.record a.cls),false⟩,a.first,a.second]

def scope (a : Parameters) (n : Nat) : Scope :=
  {names := [(a.second.id,⟨n+2,0⟩),(a.first.id,⟨n+1,0⟩),("this",⟨n,0⟩)],
   owned := [n+2,n+1,n]}

def extend (a : Parameters) (bs : Object.StorageMap) :=
  ((bs.push (some (self a.cls a.root))).push (some (param a.first.ty a.x))).push
    (some (param a.second.ty a.y))

def activation (a : Parameters) (m : Memory) : Memory :=
  ⟨extend a m.blocks,scope a m.blocks.size :: m.scopes⟩

variable {m : Memory} {a : Parameters}

theorem bindValue {v : Value} {x : Param} (direct : x.isRef = false)
    (scalar : Memory.scalarElement x.ty = true) :
    bindParam m x v = m.bind x.id false v (some x.ty) := by
  simp only [bindParam,direct,Bool.false_eq_true,ite_false]
  cases t : x.ty <;> rw [t] at scalar <;> first | rfl | contradiction

theorem enterFrame {p : Program} {name : String} {f : Func} {k : Code} {vs : Stack}
    (found : p.funcs.find? (·.name == name) = some f) (shape : f.params = params a)
    (runtime : m.constantFloor = none) (receiver : m.recordName (.ptr a.root) = .ok a.cls)
    (room : m.blocks.size + 3 ≤ 2^31)
    (val1 : a.first.isRef = false) (val2 : a.second.isRef = false)
    (t : Memory.scalarElement a.first.ty = true) (u : Memory.scalarElement a.second.ty = true) :
    enterFunction p name [.ptr a.root,a.x,a.y] k vs m =
      .ok (.live (.exec f.body :: .endCall name f.result ::
        (if f.nonThrowing then .barrier :: k else k)) vs (activation a m)) := by
  have s₀ : ¬ m.blocks.size ≥ 2^31 := by omega
  have s₁ : ¬ m.blocks.size + 1 ≥ 2^31 := by omega
  have s₂ : ¬ m.blocks.size + 2 ≥ 2^31 := by omega
  simp [enterFunction,found,shape,params,Memory.inConstant,runtime,receiver,List.foldlM,
    bindValue val1 t,bindValue val2 u,
    bindValue (x := ⟨"this",.ptr (.record a.cls),false⟩) rfl rfl,
    Memory.bind,Memory.reserve,Memory.name,Memory.enter,s₀,s₁,s₂,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

end RecordPair
end Theseus.Framework

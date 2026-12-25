import Theseus.Library.Search.Bindings
import Theseus.Library.PointerLocal
import Theseus.Library.LocalRetire

/-! Slot layout, mutation and retirement for a pair of raw iterators.
The source-specific initializers and traversal are separate. -/
namespace Theseus.Library.Search.Raw
open Logic Logic.Indexed Logic.Iter

variable {d : Template} {w : Window d} {m : Memory} {n : Names}
  {p : Program} {i j count : Nat} {k : Code} {vs : Stack} {b : Block}

def it (m : Memory) : Addr := ⟨m.blocks.size,0⟩
def stop (m : Memory) : Addr := ⟨m.blocks.size+1,0⟩

def stage (w : Window d) (n : Names) (m : Memory) (i : Nat) (b : Block) :=
  localFrame w n m
    ((m.blocks.push (some (PointerLocal.filled n.it d.elem (w.owner.addr i)))).push (some b))
    { names := [(n.stop,stop m),(n.it,it m)],owned := [m.blocks.size+1,m.blocks.size] }

def active (w : Window d) (n : Names) (m : Memory) (i : Nat) :=
  stage w n m i (PointerLocal.filled n.stop d.elem (w.owner.addr w.last))

theorem size : (active w n m i).blocks.size = m.blocks.size + 2 := by
  simp [active,stage,localFrame]

theorem prior (lt : j < m.blocks.size) :
    (stage w n m i b).blocks[j]? = m.blocks[j]? := by
  simp [stage,localFrame,Array.getElem?_push,Nat.ne_of_lt lt,Nat.ne_of_lt (Nat.lt_succ_of_lt lt)]

theorem runtime (rt : m.constantFloor = none) : (stage w n m i b).constantFloor = none := rt

theorem bound (fresh : n.Fresh) : Bound w n (stage w n m i b) := fresh.pair rfl

def once (w : Window d) (n : Names) (m : Memory) (b : Block) :=
  PointerLocal.place (params w n m) n.it b

abbrev localAt (w : Window d) (n : Names) (m : Memory) (i count : Nat) :=
  Method.padded (active w n m i) count

theorem declareFirst {info : Info} {cast : String} {e : Expr} (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 2 ≤ 2^31)
    (readAt : ∀ {r}, Bound w n r → Inputs w r → Eval p (.cast info cast e) r (.ptr (w.owner.addr w.first)) r) :
    Exec p (.seq [.decl ⟨n.it,d.ptr,false⟩ (.cast info cast e)]) (params w n m).enter
      (once w n m (PointerLocal.filled n.it d.elem (w.owner.addr w.first))) := by
  let mid := once w n m (PointerLocal.reserved n.it d.elem)
  have nz : m.blocks.size ≠ 0 := by have := inputs.data.bound; omega
  have cur : Inputs w mid := inputs.transport (fun j lt => PointerLocal.prior _ _ lt) inputs.data.runtime
  have names : Bound w n mid := fresh.single rfl
  exact PointerLocal.declare (m := params w n m) (by change m.blocks.size < 2^31; omega)
    nz (readAt names cur)

theorem declareStop {info : Info} {cast : String} {e : Expr} (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 2 ≤ 2^31)
    (readAt : ∀ {r}, Bound w n r → Inputs w r → Eval p (.cast info cast e) r (.ptr (w.owner.addr w.last)) r) :
    Exec p (.seq [.decl ⟨n.stop,d.ptr,false⟩ (.cast info cast e)])
      (once w n m (PointerLocal.filled n.it d.elem (w.owner.addr w.first)))
      (active w n m w.first) := by
  intro k vs
  let before := once w n m (PointerLocal.filled n.it d.elem (w.owner.addr w.first))
  let mid := stage w n m w.first (PointerLocal.reserved n.stop d.elem)
  let decl : Param := ⟨n.stop,d.ptr,false⟩
  let rhs := Expr.cast info cast e
  have reserve : before.reserveLocal decl = .ok (mid,stop m) := by
    have lim : ¬2147483648 ≤ m.blocks.size + 1 := by omega
    simp [Memory.reserveLocal,Memory.reserve,before,decl,once,PointerLocal.place,params,lim]
    rfl
  have init : mid.initScalar (stop m) (.ptr (w.owner.addr w.last)) =
      .ok (active w n m w.first) := by
    have el : mid.element (stop m) = .ok (PointerLocal.reserved n.stop d.elem) := by
      have atStop : mid.blocks[(stop m).block]? = some (some (PointerLocal.reserved n.stop d.elem)) := by
        simp only [mid,stage,localFrame,stop,Array.getElem?_push,Array.size_push,↓reduceIte]
      simp only [Memory.element,Memory.storageAt,show (stop m).block ≠ 0 from Nat.succ_ne_zero _,
        atStop,↓reduceIte]
      rfl
    simp only [Memory.initScalar,el,Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [mid,stage,localFrame,stop,
      active,PointerLocal.filled,
      PointerLocal.reserved,Array.setIfInBounds,Array.set_push]
  have cur : Inputs w mid := inputs.transport (fun j lt => prior lt) inputs.data.runtime
  have names : Bound w n mid := bound fresh
  have read : Eval p rhs mid (.ptr (w.owner.addr w.last)) mid := readAt names cur
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval rhs :: .initLocal info decl (stop m) :: k) vs mid) ?_ rfl ?_
  · change [startLocal decl rhs k vs before] = _
    simp only [startLocal,show decl.isRef = false by rfl,show arrayType decl.ty = false by rfl,
      Bool.false_eq_true,↓reduceIte,reserve]
    rfl
  refine (read _ _).trans (Segment.one ?_ rfl)
  change [finishLocal info decl (stop m) k (.ptr (w.owner.addr w.last)::vs) mid] = _
  simp [finishLocal,decl,Template.ptr,pop,init,Bind.bind,Except.bind,Pure.pure,Except.pure,checked]

theorem current (inputs : Inputs w m) :
    Slot (localAt w n m i count) (it m) (PointerLocal.filled n.it d.elem (w.owner.addr i))
      0 d.ptr .live (.ptr (w.owner.addr i)) := by
  have nz : m.blocks.size ≠ 0 := by have := inputs.data.bound; omega
  apply Method.slot_pad
  refine ⟨nz,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,inputs.data.runtime⟩
  simp [active,stage,localFrame,it,Array.getElem?_push]

theorem last (inputs : Inputs w m) :
    Slot (localAt w n m i count) (stop m) (PointerLocal.filled n.stop d.elem (w.owner.addr w.last))
      0 d.ptr .live (.ptr (w.owner.addr w.last)) := by
  apply Method.slot_pad
  refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,inputs.data.runtime⟩
  simp only [active,stage,localFrame,stop,Array.getElem?_push,Array.size_push,↓reduceIte]

theorem name (fresh : n.Fresh) :
    (localAt w n m i count).lookup n.it = .ok (.loc (it m)) := by
  obtain ⟨_,_,_,_,_,ne⟩ := fresh.facts
  simp [localAt,Method.padded,active,stage,localFrame,Memory.lookup,List.lookup,
    beq_eq_false_iff_ne.mpr ne]
  rfl

theorem updated (inputs : Inputs w m) :
    put (localAt w n m i count) (it m) (PointerLocal.filled n.it d.elem (w.owner.addr i))
      (.ptr (w.owner.addr (i+1))) = localAt w n m (i+1) count := by
  have slot := current (n := n) (i := i) (count := 0) inputs
  unfold localAt
  rw [Method.put_pad (m := active w n m i) slot]
  simp [show m.blocks.size < m.blocks.size + 1 + 1 by omega,put,active,stage,localFrame,it,Array.setIfInBounds,Array.set_push,PointerLocal.filled]
  rfl

private theorem plain (id : String) (t : Ty) (a : Addr) :
    Dynamic.Plain (PointerLocal.filled id t a) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem leave :
    To p (.live (.leave :: k) vs (Method.padded (active w n m i) count))
      (.live k vs (Method.padded (params w n m) (2+count))) := by
  have expired : (Method.padded (active w n m i) count).leave =
      Method.padded (params w n m) (2+count) := by
    let bs := m.blocks.push (some (PointerLocal.filled n.it d.elem (w.owner.addr i)))
    let sc := (params w n m).scopes
    let saved := PointerLocal.filled n.stop d.elem (w.owner.addr w.last)
    have eq : bs.size = m.blocks.size+1 := Array.size_push _
    change Method.release (Method.release ⟨Object.holes (bs.push (some saved)) count,sc⟩
      (m.blocks.size+1)) m.blocks.size = _
    rw [← eq,LocalRetire.release (plain _ _ _) rfl]
    unfold bs
    rw [LocalRetire.release (plain _ _ _) rfl,show count+1+1 = 2+count by omega]
    rfl
  rw [← expired]
  apply Arguments.leave
  simp [Memory.actions,Method.padded,active,stage,localFrame,Memory.noExits]

end Theseus.Library.Search.Raw

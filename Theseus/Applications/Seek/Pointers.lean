import Theseus.Applications.Seek.Session
import Theseus.Library.PointerLocal
import Theseus.Library.LocalRetire

/-! The two pointer locals use distinct names in a single scope. Each
initializer forms its endpoint after the new name has been installed. -/
namespace Theseus.Applications.Seek

open Library Library.Search
open Logic Logic.Indexed

theorem facts {n : Names} (h : n.Fresh) :
    n.values ≠ n.range ∧ n.values ≠ n.it ∧ n.values ≠ n.stop ∧ n.range ≠ n.it ∧
      n.range ≠ n.stop ∧ n.it ≠ n.stop := by
  have distinct := h.distinct
  simp at distinct
  exact ⟨distinct.1.1,distinct.1.2.1,distinct.1.2.2,distinct.2.1.1,
    distinct.2.1.2,distinct.2.2⟩

theorem pair {d : Template} {w : Window d} {n : Names} {m : Memory}
    {bs : Array (Option Block)} {sc : Scope} {a b : Addr}
    (h : n.Fresh) (names : sc.names = [(n.stop,b),(n.it,a)]) :
    Bound w n (localFrame w n m bs sc) := by
  obtain ⟨_,vi,vs,ri,rs,_⟩ := facts h
  apply bindings h
  · simp [names,List.lookup,beq_eq_false_iff_ne.mpr vi,beq_eq_false_iff_ne.mpr vs]
  · simp [names,List.lookup,beq_eq_false_iff_ne.mpr ri,beq_eq_false_iff_ne.mpr rs]

theorem single {d : Template} {w : Window d} {n : Names} {m : Memory}
    {bs : Array (Option Block)} {sc : Scope} {a : Addr}
    (h : n.Fresh) (names : sc.names = [(n.it,a)]) :
    Bound w n (localFrame w n m bs sc) := by
  obtain ⟨_,vi,_,ri,_,_⟩ := facts h
  apply bindings h
  · simp [names,List.lookup,beq_eq_false_iff_ne.mpr vi]
  · simp [names,List.lookup,beq_eq_false_iff_ne.mpr ri]

namespace Raw
variable [labels : Labels]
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

omit labels in
theorem size : (active w n m i).blocks.size = m.blocks.size + 2 := by
  simp [active,stage,localFrame]

omit labels in
theorem prior (lt : j < m.blocks.size) :
    (stage w n m i b).blocks[j]? = m.blocks[j]? := by
  simp [stage,localFrame,Array.getElem?_push,Nat.ne_of_lt lt,Nat.ne_of_lt (Nat.lt_succ_of_lt lt)]

omit labels in
theorem runtime (rt : m.constantFloor = none) : (stage w n m i b).constantFloor = none := rt

omit labels in
theorem bound (fresh : n.Fresh) : Bound w n (stage w n m i b) := pair fresh rfl

def once (w : Window d) (n : Names) (m : Memory) (b : Block) :=
  PointerLocal.place (params w n m) n.it b

theorem first (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 2 ≤ 2^31) :
    Exec p (Marked.init d n .raw) (params w n m).enter
      (once w n m (PointerLocal.filled n.it d.elem (w.owner.addr w.first))) := by
  let mid := once w n m (PointerLocal.reserved n.it d.elem)
  have nz : m.blocks.size ≠ 0 := by have := inputs.data.bound; omega
  have cur : Inputs w mid := inputs.transport (fun j lt => PointerLocal.prior _ _ lt) inputs.data.runtime
  have names : Bound w n mid := single fresh rfl
  exact PointerLocal.declare (m := params w n m) (by change m.blocks.size < 2^31; omega)
    nz (names.first cur _ _)

theorem second (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 2 ≤ 2^31) :
    Exec p (Marked.finish d n .raw)
      (once w n m (PointerLocal.filled n.it d.elem (w.owner.addr w.first)))
      (active w n m w.first) := by
  intro k vs
  let before := once w n m (PointerLocal.filled n.it d.elem (w.owner.addr w.first))
  let mid := stage w n m w.first (PointerLocal.reserved n.stop d.elem)
  let decl : Param := ⟨n.stop,d.ptr,false⟩
  let rhs := (cpp_select% (Framework.Part.binding (Marked.finish d n .raw))).2
  let info := rhs.info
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
  have read : Eval p rhs mid (.ptr (w.owner.addr w.last)) mid := names.last cur _ _
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval rhs :: .initLocal info decl (stop m) :: k) vs mid) ?_ rfl ?_
  · change [startLocal decl rhs k vs before] = _
    simp only [startLocal,show decl.isRef = false by rfl,show arrayType decl.ty = false by rfl,
      Bool.false_eq_true,↓reduceIte,reserve]
    rfl
  refine (read _ _).trans (Segment.one ?_ rfl)
  change [finishLocal info decl (stop m) k (.ptr (w.owner.addr w.last)::vs) mid] = _
  simp [finishLocal,decl,Template.ptr,pop,init,Bind.bind,Except.bind,Pure.pure,Except.pure,checked]

theorem start (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (entry d n .raw k) vs (params w n m).enter)
      (.live (testCode d n .raw ++ tail d n .raw k) vs (active w n m w.first)) :=
  (first fresh inputs space _ _).trans ((second fresh inputs space _ _).trans (Segment.one rfl rfl))

omit labels in
private theorem plain (id : String) (t : Ty) (a : Addr) :
    Dynamic.Plain (PointerLocal.filled id t a) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit labels in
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
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,Method.padded,active,stage,localFrame,empty]

end Raw
end Theseus.Applications.Seek

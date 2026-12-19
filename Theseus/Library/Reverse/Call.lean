import Theseus.Library.Reverse.Steps
import Theseus.Library.Reverse.Contract

/-! Invocation, loop frame and teardown. A fresh pair of parameters and
the local left index survive each iteration. The completed-iteration count
also measures the number of temporary tombstones. -/

namespace Theseus.Library.Reverse

open Logic Logic.Indexed

def vars (m : Memory) (a : Addr) : Vars :=
  ⟨⟨m.blocks.size,0⟩,⟨m.blocks.size+1,0⟩,⟨m.blocks.size+2,0⟩,a⟩

def param (ty : Ty) (v : Value) : Block :=
  {storage := .auto, size := 1, ty := some ty, fill := .uninit,
   cells := (∅ : Std.TreeMap Nat Value).insert 0 v}

def parameters (s : Source) (m : Memory) (a : Addr) : Scope :=
  {names := [(s.nId,(vars m a).n), (s.dataId,(vars m a).data)],
   owned := [m.blocks.size+1,m.blocks.size]}

def indexScope (s : Source) (m : Memory) (a : Addr) : Scope :=
  {names := [(s.iId,(vars m a).i)], owned := [m.blocks.size+2]}

def boundParams (s : Source) (m : Memory) (a : Addr) (len : Nat) : Memory :=
  ⟨(m.blocks.push (some (param (.ptr .int) (.ptr a)))).push (some (param .int (.num len))),
   parameters s m a :: m.scopes⟩

def atLoop (s : Source) (m : Memory) (a : Addr) (len : Nat) : Memory :=
  localMem (boundParams s m a len) s.iId (initialized s.iId 0)

variable {s : Source} {p : Program} {m cur : Memory} {a : Addr}
  {i n len : Nat} {bi bn b : Block} {k : Code} {vs : Stack}

theorem atLoop_preserves (j : Nat) (lt : j < m.blocks.size) :
    (atLoop s m a len).blocks[j]? = m.blocks[j]? := by
  simp only [atLoop,localMem,boundParams,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem atLoop_runtime (runtime : m.constantFloor = none) :
    (atLoop s m a len).constantFloor = none := by
  simpa [Memory.constantFloor,atLoop,localMem,boundParams,parameters] using runtime

theorem atLoop_at (r : Range m a len) (ok : s.Valid) :
    At s (atLoop s m a len) (vars m a) 0 len (initialized s.iId 0) (param .int (.num len)) := by
  have names := ok.distinct
  simp at names
  obtain ⟨⟨ti,tn,td⟩,⟨ins,ids⟩,nd⟩ := names
  obtain ⟨b,hb,_⟩ := r.allocated
  have within := (Array.getElem?_eq_some_iff.mp hb).choose
  have rt := atLoop_runtime (s := s) (a := a) (len := len) r.runtime
  refine ⟨?_,?_,?_,⟨param (.ptr .int) (.ptr a),?_⟩,?_,?_,?_,by simp [td,ti,tn]⟩
  · simp [atLoop,localMem,boundParams,parameters,Memory.lookup,List.lookup,
      beq_eq_false_iff_ne.mpr (Ne.symm ids),beq_eq_false_iff_ne.mpr (Ne.symm nd)]
    rfl
  · simp [atLoop,localMem,boundParams,parameters,Memory.lookup,List.lookup,
      beq_eq_false_iff_ne.mpr (Ne.symm ins)]
    rfl
  · simpa [localAddr,vars,boundParams,atLoop] using
      local_lookup (boundParams s m a len) s.iId (initialized s.iId 0)
  · refine ⟨?_,?_,Nat.zero_lt_one,rfl,rfl,rfl,Std.TreeMap.getD_insert_self,trivial,rt⟩
    · change m.blocks.size ≠ 0; omega
    · simp only [atLoop,localMem,boundParams,vars,Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split
  · refine ⟨by simp [vars],?_,Nat.zero_lt_one,rfl,rfl,rfl,Std.TreeMap.getD_insert_self,trivial,rt⟩
    simp only [atLoop,localMem,boundParams,vars,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  · refine ⟨by simp [vars],?_,Nat.zero_lt_one,rfl,rfl,rfl,Std.TreeMap.getD_insert_self,trivial,rt⟩
    simp only [atLoop,localMem,boundParams,vars,Array.getElem?_push,Array.size_push]
    rfl
  · simp [vars]; omega

theorem invoke_to_loop {info : Info} {order : List Nat} {args : Stack}
    (defn : s.Matches p) (ok : s.Valid) (r : Range m a len)
    (room : m.blocks.size + cost len ≤ 2^31)
    (hd : gather order args = ([.ptr a, .num len], vs)) :
    To p (.live (.invoke info s.fn order :: k) args m)
      (.live (.exec s.loop :: .leave :: .endCall s.fn .void :: k) vs (atLoop s m a len)) := by
  unfold cost at room
  let head := State.live (.exec (.block [s.init,s.loop]) :: .endCall s.fn .void :: k)
    vs (boundParams s m a len)
  refine To.step (u := head) ?_ rfl ?_
  · change [(dispatch p (.invoke info s.fn order) k args m).2] = [head]
    unfold Source.Matches at defn
    have hm : isMethod p s.fn = false := by
      simp [isMethod,ok.direct,defn,Source.func,ok.plain]
    have runtime : m.inConstant = false := by simp [Memory.inConstant,r.runtime]
    have limit : ¬m.blocks.size ≥ 2^31 := by omega
    have next : ¬m.blocks.size+1 ≥ 2^31 := by omega
    let once : Memory := ⟨m.blocks.push (some (param (.ptr .int) (.ptr a))),
      {names := [(s.dataId,(vars m a).data)],owned := [m.blocks.size]} :: m.scopes⟩
    have bindData : bindParam m.enter ⟨s.dataId,.ptr .int,false⟩ (.ptr a) = .ok once := by
      simp [bindParam, Memory.bind, Memory.enter, Memory.reserve, limit, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
      rfl
    have bindN : bindParam once ⟨s.nId,.int,false⟩ (.num len) =
        .ok (boundParams s m a len) := by
      have bound : ¬once.blocks.size ≥ 2^31 := by simpa [once] using next
      simp [bindParam, Memory.bind, Memory.reserve, bound, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
      rw [show once.blocks.size = m.blocks.size + 1 by simp [once]]
      rfl
    simp only [dispatch,ok.direct,Bool.false_eq_true,ite_false,invoke,hd,hm]
    simp [enterFunction,defn,Source.func,runtime,ok.plain,List.foldlM,bindData,bindN,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  · have size : (boundParams s m a len).blocks.size = m.blocks.size + 2 := by simp [boundParams]
    exact Arguments.block.trans (exec_init s (by omega) (by omega) _ _)

/-- No member, array or destructor to recursively retire in a private slot. -/
def Plain (b : Block) : Prop :=
  b.storage = .auto ∧ b.whole = none ∧ b.elements = none ∧ b.pending = none ∧ b.fields = []

structure Frame (s : Source) (m cur : Memory) (a : Addr) (i : Nat) : Prop where
  within : a.block < m.blocks.size
  scopes : cur.scopes = indexScope s m a :: parameters s m a :: m.scopes
  size : cur.blocks.size = m.blocks.size + 3 + i
  other : ∀ j, j < m.blocks.size → j ≠ a.block → cur.blocks[j]? = m.blocks[j]?
  buffer : ∀ b, m.blocks[a.block]? = some (some b) →
    ∃ cells, cur.blocks[a.block]? = some (some {b with cells})
  localSlots : ∀ j, m.blocks.size ≤ j → j < m.blocks.size + 3 →
    ∃ b, cur.blocks[j]? = some (some b) ∧ Plain b
  retired : ∀ j, m.blocks.size + 3 ≤ j → j < cur.blocks.size → cur.blocks[j]? = some none

theorem atLoop_frame (r : Range m a len) : Frame s m (atLoop s m a len) a 0 := by
  have size : (atLoop s m a len).blocks.size = m.blocks.size + 3 := by
    simp [atLoop,localMem,boundParams]
  obtain ⟨b,hb,_⟩ := r.allocated
  refine ⟨(Array.getElem?_eq_some_iff.mp hb).choose,?_,size,(fun j lt _ => atLoop_preserves j lt),?_,?_,by omega⟩
  · simp [atLoop,localMem,boundParams,localAddr,vars,indexScope]
  · intro b hb
    exact ⟨b.cells,(atLoop_preserves _ (Array.getElem?_eq_some_iff.mp hb).choose).trans hb⟩
  · intro j lo hi
    have eq : j = m.blocks.size ∨ j = m.blocks.size+1 ∨ j = m.blocks.size+2 := by omega
    rcases eq with rfl|rfl|rfl <;>
      simp only [atLoop,localMem,boundParams,Array.getElem?_push,Array.size_push] <;>
      repeat' first | contradiction | omega | split | simp [Plain,initialized,param,reserved]

theorem Frame.range (f : Frame s m cur a i) (r : Range m a len) : Range cur a len := by
  obtain ⟨b,hb,ty,el,sz⟩ := r.allocated
  obtain ⟨cells,hc⟩ := f.buffer b hb
  refine ⟨r.nz,⟨_,hc,ty,el,sz⟩,?_⟩
  simpa [Memory.constantFloor,f.scopes,indexScope,parameters] using r.runtime

private theorem Frame.plain {j : Nat} (f : Frame s m cur a i) (lo : m.blocks.size ≤ j)
    (hi : j < m.blocks.size + 3) (hb : cur.blocks[j]? = some (some b)) : Plain b := by
  obtain ⟨c,hc,plain⟩ := f.localSlots j lo hi
  cases Option.some.inj (Option.some.inj (hc.symm.trans hb))
  exact plain

theorem Frame.step (f : Frame s m cur a i) (h : At s cur (vars m a) i n bi bn)
    (old : cur.blocks[a.block]? = some (some b)) (x y : Int) :
    Frame s m (after cur (vars m a) i n bi bn b x y) a (i+1) := by
  have size := f.size
  have within := f.within
  refine ⟨f.within,f.scopes,by rw [after_size,size]; omega,?_,?_,?_,?_⟩
  · intro j lt ne
    exact (after_other (by omega) (by simp [vars]; omega)
      (by simp [vars]; omega) (Ne.symm ne)).trans (f.other j lt ne)
  · intro original present
    obtain ⟨cells,prior⟩ := f.buffer original present
    cases Option.some.inj (Option.some.inj (prior.symm.trans old))
    exact ⟨_,after_base old h⟩
  · intro j lo hi
    have next := h.after b x y
    have eq : j = m.blocks.size ∨ j = m.blocks.size+1 ∨ j = m.blocks.size+2 := by omega
    rcases eq with rfl | rfl | rfl
    · obtain ⟨q,eq,plain⟩ := f.localSlots _ lo hi
      exact ⟨q,(after_other (by omega) (by simp [vars]) (by simp [vars])
        (Nat.ne_of_lt within)).trans eq,plain⟩
    · exact ⟨_,next.right.present,f.plain (b := bn) lo hi h.right.present⟩
    · exact ⟨_,next.left.present,f.plain (b := bi) lo hi h.left.present⟩
  · intro j lo hi
    rw [after_size] at hi
    by_cases endSlot : j = cur.blocks.size
    · subst j
      simp only [after,put,Array.getElem?_push,Array.size_setIfInBounds,↓reduceIte]
    · have lt : j < cur.blocks.size := by omega
      exact (after_other lt (by simp [vars]; omega) (by simp [vars]; omega)
        (by simp [vars]; omega)).trans (f.retired j lo lt)

private def releaseOne (cur : Memory) (j : Nat) : Memory :=
  match cur.blocks[j]? with
  | some (some {storage := .member, ..}) => cur
  | _ => cur.expire j

private theorem release_plain {j : Nat} (hb : cur.blocks[j]? = some (some b)) (ok : Plain b) :
    releaseOne cur j = {cur with blocks := cur.blocks.setIfInBounds j none} := by
  obtain ⟨storage,whole,elements,pending,fields⟩ := ok
  have eq : Memory.retire cur.blocks.size cur.blocks j = cur.blocks.setIfInBounds j none := by
    have lt := (Array.getElem?_eq_some_iff.mp hb).choose
    cases size : cur.blocks.size with
    | zero => omega
    | succ k =>
      rw [Memory.retire,hb]
      simp [whole,elements,pending,fields]
  cases b
  simp only at storage
  subst_vars
  simp [releaseOne,hb,Memory.expire,eq]

private def released (m cur : Memory) : Memory :=
  let bs := (cur.blocks.setIfInBounds (m.blocks.size+2) none).setIfInBounds (m.blocks.size+1) none
  ⟨bs.setIfInBounds m.blocks.size none, m.scopes⟩

private theorem Frame.release (f : Frame s m cur a i) : cur.leave.leave = released m cur := by
  obtain ⟨bi,hi,pi⟩ := f.localSlots (m.blocks.size + 2) (by omega) (by omega)
  obtain ⟨bn,hn,pn⟩ := f.localSlots (m.blocks.size + 1) (by omega) (by omega)
  obtain ⟨bd,hd,pd⟩ := f.localSlots m.blocks.size (by omega) (by omega)
  let entered : Memory := {cur with scopes := parameters s m a :: m.scopes}
  let first : Memory := {entered with blocks := cur.blocks.setIfInBounds (m.blocks.size+2) none}
  have leave : cur.leave = first := by
    simp only [Memory.leave,f.scopes,indexScope,List.foldl_cons,List.foldl_nil]
    exact release_plain (cur := entered) hi pi
  rw [leave]
  let second : Memory := {first with scopes := m.scopes}
  change releaseOne (releaseOne second (m.blocks.size+1)) m.blocks.size = released m cur
  have nSlot : second.blocks[m.blocks.size+1]? = some (some bn) := by
    simp only [second,first,Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+2 ≠ m.blocks.size+1),hn]
  rw [release_plain nSlot pn]
  apply release_plain (b := bd) _ pd
  simp only [second,first,Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+1 ≠ m.blocks.size),
    Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+2 ≠ m.blocks.size),hd]

private theorem Frame.path (f : Frame s m cur a i) (ok : s.Valid) :
    To p (.live (.leave :: .endCall s.fn .void :: k) vs cur)
      (.live k (.unit :: vs) cur.leave.leave) := by
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  refine (To.leave ?_).trans ?_
  · simp [Memory.actions,f.scopes,indexScope,empty]
  refine To.step (u := .live (.leave :: k) (.unit :: vs) cur.leave) ?_ rfl (To.leave ?_)
  · change [fallthrough s.fn .void k vs cur.leave] = _
    simp [fallthrough,ok.notMain]
    rfl
  · have sc : cur.leave.scopes = parameters s m a :: m.scopes := by
      simp only [Memory.leave,f.scopes,indexScope,List.foldl_cons,List.foldl_nil]
      split <;> rfl
    simp [Memory.actions,sc,parameters,empty]

theorem Frame.exit (f : Frame s m cur a (len / 2)) (ok : s.Valid) :
    To p (.live (.leave :: .endCall s.fn .void :: k) vs cur)
      (.live k (.unit :: vs) cur.leave.leave) ∧ Restored m cur.leave.leave a len ∧
    (∀ j, j < m.blocks.size → cur.leave.leave.blocks[j]? = cur.blocks[j]?) := by
  have prior : ∀ j, j < m.blocks.size → cur.leave.leave.blocks[j]? = cur.blocks[j]? := by
    intro j lt
    rw [f.release]
    simp only [released,Array.getElem?_setIfInBounds]
    repeat' first | rfl | omega | split
  refine ⟨f.path ok,?_,prior⟩
  have size := f.size
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [f.release]; rfl
  · simp [f.release,released,cost,size,Nat.add_assoc]
  · intro j lt ne
    exact (prior j lt).trans (f.other j lt ne)
  · intro j lo hi
    rw [f.release] at hi ⊢
    simp only [released,Array.size_setIfInBounds] at hi
    simp only [released,Array.size_setIfInBounds,Array.getElem?_setIfInBounds]
    repeat' first | rfl | omega | split | apply f.retired
  · intro b hb
    rw [prior _ f.within]
    exact f.buffer b hb

end Theseus.Library.Reverse

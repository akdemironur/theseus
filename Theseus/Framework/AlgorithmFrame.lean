import Theseus.Framework.AlgorithmRange
import Theseus.Library.Reverse.Local
import Theseus.Library.LocalRetire
import Theseus.Logic.PreInc

/-! Caller references and the copied scalar key reside in the parameter
scope. A nested scope holds the signed counter. Cursor updates commute
with both scopes and with any number of retired receiver slots. -/
namespace Theseus.Framework.Algorithm.Count
open Library Logic Logic.Iter Logic.Indexed

variable {p : Program} {d : Dict} {w : Range d} {m : Memory} {i n paid : Nat} {c : Block}
  {k : Code} {vs : Stack}

def params (w : Range d) (m : Memory) : Memory :=
  ⟨m.blocks.push (some (Method.param d.elem (.num w.key))),
    {names := [(d.key,⟨m.blocks.size,0⟩),(d.stop,w.stop.loc),(d.it,w.it.loc)],
     owned := [m.blocks.size]} :: m.scopes⟩

def active (w : Range d) (m : Memory) (n : Nat) :=
  Reverse.localMem (params w m) d.hits (Reverse.initialized d.hits n)

def state (w : Range d) (m : Memory) (n paid : Nat) := Method.padded (active w m n) paid

theorem size : (state w m n paid).blocks.size = m.blocks.size + 2 + paid := by
  simp [state,Method.padded_size,active,params,Reverse.localMem]

theorem prior (lt : i < m.blocks.size) : (state w m n paid).blocks[i]? = m.blocks[i]? := by
  have h : i < (active w m n).blocks.size := by
    simp [active,Reverse.localMem,params]; omega
  refine (Object.holes_at h paid).trans ?_
  simp [active,Reverse.localMem,params,Array.getElem?_push,Nat.ne_of_lt lt,
    Nat.ne_of_lt (Nat.lt_succ_of_lt lt)]

theorem Ready.insideFrame (h : Ready w m i c) : Ready w (state w m n paid) i c :=
  h.transport (fun _ lt => prior lt) h.pointer.runtime

theorem Accepted.distinct (ok : Accepted p d) : d.it ≠ d.stop ∧ d.it ≠ d.key ∧
    d.it ≠ d.hits ∧ d.stop ≠ d.key ∧ d.stop ≠ d.hits ∧ d.key ≠ d.hits := by
  have h : [d.it,d.stop,d.key,d.hits].Nodup := ok.fresh
  simp at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2.1.1,h.2.1.2,h.2.2⟩

theorem Accepted.bound (ok : Accepted p d) : Bound w (state w m n paid) := by
  obtain ⟨a,b,c,e,f,_⟩ := ok.distinct
  constructor <;> simp [state,active,Method.padded,Reverse.localMem,params,
    Memory.lookup,List.findSome?,List.lookup,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,
    beq_eq_false_iff_ne.mpr c,beq_eq_false_iff_ne.mpr e,beq_eq_false_iff_ne.mpr f] <;> rfl

theorem Accepted.key (ok : Accepted p d) (h : Ready w m i c) :
    Eval p d.needle (state w m n paid).enter (.num w.key)
    (state w m n paid).enter := by
  let a : Addr := ⟨m.blocks.size,0⟩
  have nz : m.blocks.size ≠ 0 := by have := h.span.firstValid.live.bound; omega
  have keySlot : Slot (params w m) a (Method.param d.elem (.num w.key)) 0 d.elem .live
      (.num w.key) :=
    ⟨nz,by simp [a,params],Nat.zero_lt_one,rfl,rfl,rfl,rfl,
      by unfold Dict.elem; cases d.kind <;> trivial,h.pointer.runtime⟩
  have lookup : (state w m n paid).enter.lookup d.key = .ok (.loc a) := by
    simp [state,active,Method.padded,Reverse.localMem,params,Memory.lookup,Memory.enter,List.findSome?,
      List.lookup,beq_eq_false_iff_ne.mpr ok.distinct.2.2.2.2.2]
    rfl
  have lifted : Slot (state w m n paid) a (Method.param d.elem (.num w.key)) 0 d.elem .live
      (.num w.key) := Method.slot_pad (Reverse.local_preserves _ _ keySlot)
  exact eval_read (Eval.var lookup) (lifted.transport rfl h.pointer.runtime) (by simp)

theorem Bound.enter (h : Bound w m) : Bound w m.enter := ⟨h.it,h.stop⟩

private theorem Ready.counter (h : Ready w m i c) :
    Slot (active w m n) (Reverse.localAddr (params w m)) (Reverse.initialized d.hits n)
      0 .int .live (.num n) :=
  Reverse.local_slot _ _ (by simp [params]) h.pointer.runtime

theorem Ready.increment (h : Ready w m i c) (safe : Fits ((n : Int)+1)) :
    d.updateHole.Run p (state w m n paid).enter.enter
      (.loc (Reverse.localAddr (params w m))) (state w m (n+1) paid).enter.enter := by
  let a := Reverse.localAddr (params w m)
  let b := Reverse.initialized d.hits n
  have current : Slot (state w m n paid).enter.enter a b 0 .int .live (.num n) :=
    (Method.slot_pad h.counter).transport rfl h.pointer.runtime
  have lookup : (state w m n paid).enter.enter.lookup d.hits = .ok (.loc a) :=
    Reverse.local_lookup (params w m) d.hits (Reverse.initialized d.hits n)
  have write : put (state w m n paid) a b (.num ((n : Int)+1)) = state w m (n+1) paid := by
    unfold state
    rw [Method.put_pad (h.counter (n := n))]
    simp [put,active,Reverse.localMem,Reverse.localAddr,Array.setIfInBounds,Array.set_push]
    rfl
  refine ⟨OrdinaryEval.plain ?_,?_⟩
  · change Eval p d.bump _ _ _
    unfold Dict.bump
    cases mode : d.sites.assignment with
    | none =>
      refine Eval.preinc (Eval.var lookup) rfl current.modifiable (current.load (by simp)) safe ?_
      rw [current.write]
      exact congrArg Except.ok (congrArg (fun t : Memory => t.enter.enter) write)
    | some loc =>
      obtain ⟨read,one⟩ := loc
      have unit : Eval p (.lit (Dict.info one .int) 1) (state w m n paid).enter.enter
          (.num 1) (state w m n paid).enter.enter := by
        have eq : literal (Dict.info one .int) 1 = .num 1 := by change convert .int 1 = _; rfl
        rw [← eq]
        exact Eval.lit
      rw [← write]
      exact eval_assign (Eval.add rfl (fun _ _ => rfl)
        (eval_read (Eval.var lookup) current (by simp)) unit safe) (Eval.var lookup) current
  · change (state w m (n+1) paid).blocks.size = (state w m n paid).blocks.size + 0
    simp only [size,Nat.add_zero]

theorem Ready.observe (h : Ready w m i c) :
    d.resultHole.Run p (state w m n paid) (.num n) (state w m n paid) :=
  ⟨OrdinaryEval.plain (eval_read (Eval.var (Reverse.local_lookup (params w m) d.hits (Reverse.initialized d.hits n)))
    (Method.slot_pad h.counter) (by simp)),rfl⟩

theorem Ready.write_cursor (h : Ready w m i c) :
    moved w (state w m n paid) i c = state w (moved w m i c) n paid := by
  have slot : Slot (params w m) w.it.field c w.it.generation d.ptr .live
      (.ptr (w.owner.addr i)) := by
    have lt := (Array.getElem?_eq_some_iff.mp h.pointer.present).choose
    exact h.pointer.transport (by simp [params,Array.getElem?_push,Nat.ne_of_lt lt]) h.pointer.runtime
  unfold state active moved
  rw [Method.put_pad (Reverse.local_preserves _ _ slot),Reverse.put_local slot]
  have lt := (Array.getElem?_eq_some_iff.mp h.pointer.present).choose
  simp [params,put,Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt]

def tail (d : Dict) (k : Code) : Code :=
  .exec (.ret (some d.result)) :: .leave :: .endCall d.name .int :: k

abbrev code (d : Dict) := loopTest d.more d.body .skip

theorem Accepted.launch {info : Info} {stack : Stack} {order : List Nat} (ok : Accepted p d)
    (h : Ready w m i c) (room : m.blocks.size + 2 ≤ 2^31)
    (hd : gather order stack = ([.loc w.it.loc,.loc w.stop.loc,.num w.key],vs)) :
    To p (.live (.invoke info d.name order :: k) stack m)
      (.live (code d ++ tail d k) vs (state w m 0 0)) := by
  let one : Memory := ⟨m.blocks,{names := [(d.it,w.it.loc)]} :: m.scopes⟩
  let two : Memory := ⟨m.blocks,{names := [(d.stop,w.stop.loc),(d.it,w.it.loc)]} :: m.scopes⟩
  have found : p.funcs.find? (·.name == d.name) = some d.fn := ok.body
  have hm : isMethod p d.name = false := by simp [isMethod,d.direct,found,Dict.fn,ok.free]
  have runtime : m.inConstant = false := by simp [Memory.inConstant,h.pointer.runtime]
  obtain ⟨b,elem⟩ := h.left.element h.pointer
  obtain ⟨z,last⟩ := h.right.element h.endSlot.choose_spec
  have first : bindParam m.enter ⟨d.it,d.iterator,true⟩ (.loc w.it.loc) = .ok one := by
    have live : m.enter.element w.it.loc = .ok b := elem
    simp [bindParam,Memory.bind,live,Bind.bind,Except.bind]
    rfl
  have second : bindParam one ⟨d.stop,d.iterator,true⟩ (.loc w.stop.loc) = .ok two := by
    have live : one.element w.stop.loc = .ok z := last
    simp [bindParam,Memory.bind,live,Bind.bind,Except.bind]
    rfl
  have third : bindParam two ⟨d.key,d.elem,false⟩ (.num w.key) = .ok (params w m) := by
    have space : ¬2147483648 ≤ m.blocks.size := by omega
    unfold params Dict.elem
    cases d.kind <;> simp [bindParam,Library.Search.Scalar.ty,Memory.bind,Memory.reserve,two,
      space] <;> rfl
  refine To.step (u := .live (.exec d.fn.body :: .endCall d.name .int :: k) vs (params w m))
    ?_ rfl ?_
  · change [(dispatch p (.invoke info d.name order) k stack m).2] = _
    simp only [dispatch,d.direct,Bool.false_eq_true,ite_false,invoke,hd,hm]
    simp [enterFunction,found,Dict.fn,runtime,ok.free,List.foldlM,first,second,third,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have room' : (params w m).blocks.size < 2^31 := by simp [params]; omega
  refine Arguments.block.trans (Arguments.seq.trans ?_)
  have zero : literal (Dict.info d.sites.initial .int) 0 = .num 0 := by
    change convert .int 0 = _
    rfl
  refine (Arguments.declLit (i := Dict.info d.sites.initial .int) (n := 0) (out := active w m 0)
    (Reverse.local_reserve (params w m) d.hits room')
    (by rw [zero]; exact Reverse.local_init (m := params w m) d.hits 0 (by simp [params]))).trans ?_
  exact Segment.one rfl rfl

theorem Ready.finish (h : Ready w m i c) (ordinary : Object.Ordinary k) :
    To p (.live (tail d k) vs (state w m n paid))
      (.live k (.num n :: vs) (Method.padded m (2 + paid))) := by
  let mid := state w m n paid
  let jump := Instr.jump .ret :: .leave :: .endCall d.name .int :: k
  have done := (h.observe (p := p) (n := n) (paid := paid)).eval jump vs ordinary
  have plain : Dynamic.Plain (Reverse.initialized d.hits n) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have closed : mid.leave = Method.padded (params w m) (paid+1) :=
    LocalRetire.release plain rfl
  have arg : Dynamic.Plain (Method.param d.elem (.num w.key)) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have exited : (Method.padded (params w m) (paid+1)).leave =
      Method.padded m (2+paid) := by
    rw [show 2+paid = paid+1+1 by omega]
    exact LocalRetire.release arg rfl
  refine To.step (u := .live (.eval d.result :: jump) vs mid) rfl rfl (done.trans ?_)
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  refine (Arguments.jumpScope (by simp [Memory.actions,state,Method.padded,active,Reverse.localMem,empty])).trans ?_
  rw [closed,← exited]
  refine To.step (u := .live (.leave :: k) (.num n::vs)
    (Method.padded (params w m) (paid+1))) rfl rfl ?_
  exact Arguments.leave (by simp [Memory.actions,Method.padded,params,empty])

end Theseus.Framework.Algorithm.Count

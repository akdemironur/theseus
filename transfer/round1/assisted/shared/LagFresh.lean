import Theseus.Framework.Discharge
import Theseus.Framework.Automatic.PublicClass
import Theseus.Framework.AllocatingMethod

namespace Transfer.Fresh
open Theseus Logic Logic.Indexed Framework Library Library.Method Library.PointerLocal

def scalar (x : Int) : Block :=
  {storage := .dynamic false, size := 1, ty := some .int, fill := .uninit
   cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num x)}

def pushed (m : Memory) (x : Int) := Dynamic.install m (scalar x)

def fresh (m : Memory) : Addr := ⟨m.blocks.size + 1, 0⟩

def memory (m : Memory) (id : String) (x : Int) :=
  pushed (place m id (filled id .int (fresh m))) x

variable {m out : Memory} {p : Program} {i j u : Info} {a : Addr} {b : Block} {x : Int}
  {id input cls : String} {t : Ty} {v w : Value} {g : Nat} {q : Option Nat}
  {e : Expr} {k : Code} {vs : Stack}

theorem alloc (ty : i.ty = .ptr .int) (arg : Eval p e m (.num x) m)
    (room : m.blocks.size < 2^31) :
    Eval p (.newObj i none (some e)) m (.ptr (addr m)) (pushed m x) := by
  intro k vs
  refine To.step (u := .live (.eval e :: .alloc i true :: k) vs m) ?_ rfl ?_
  · change [State.live (newObjectCode i (some e) ++ k) vs m] = _
    simp [newObjectCode,ty]
  refine (arg _ _).trans (Segment.one ?_ rfl)
  have limit := Nat.not_le.mpr room
  change [Theseus.allocate i true k (.num x :: vs) m] = _
  simp [Theseus.allocate,ty,pop,Memory.alloc,Memory.reserve,limit,Theseus.checked,Bind.bind,Except.bind,
    Pure.pure,Except.pure]
  exact ⟨rfl,rfl⟩

theorem declare (ty : i.ty = .ptr .int) (room : m.blocks.size + 2 ≤ 2^31)
    (nz : m.blocks.size ≠ 0) (ne : id ≠ input)
    (name : m.lookup input = .ok (.loc a)) (val : Slot m a b g .int .live (.num x)) :
    Exec p (.seq [.decl ⟨id,.ptr .int,false⟩ (.newObj i none
      (some (.cast j "LValueToRValue" (.var u input))))]) m.enter (memory m id x) := by
  intro k vs
  let R := place m id (reserved id .int)
  have read : R.lookup input = .ok (.loc a) := by
    simpa [R,place,Memory.lookup,List.lookup,List.findSome?,beq_eq_false_iff_ne.mpr ne,
      beq_eq_false_iff_ne.mpr (Ne.symm ne)] using name
  have arg : Eval p (.cast j "LValueToRValue" (.var u input)) R (.num x) R :=
    eval_read (Eval.var read) (PointerLocal.slot _ _ val) (by intro eq; cases eq)
  have path := alloc ty arg (show R.blocks.size < 2^31 by simp [R,place]; omega)
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.newObj i none (some (.cast j "LValueToRValue" (.var u input)))) ::
    .initLocal i ⟨id,.ptr .int,false⟩ (addr m) :: k) vs R) ?_ rfl ?_
  · change [startLocal ⟨id,.ptr .int,false⟩ (.newObj i none (some (.cast j "LValueToRValue" (.var u input)))) k vs m.enter] = _
    simp [startLocal,arrayType,PointerLocal.reserve (show m.blocks.size < 2^31 by omega),Expr.info,R]
  refine (path _ _).trans (Segment.one ?_ rfl)
  change [finishLocal i ⟨id,.ptr .int,false⟩ (addr m) k (.ptr (addr R) :: vs) (pushed R x)] = _
  have init : (pushed R x).initScalar (addr m) (.ptr (addr R)) = .ok (memory m id x) := by
    simp [R,pushed,Dynamic.install,memory,fresh,Memory.initScalar,Memory.element,Memory.storageAt,place,
      addr,nz,Bind.bind,Except.bind,Pure.pure,Except.pure,filled,reserved,Array.setIfInBounds,Array.set_push,
      Array.getElem?_push]
    intro impossible; omega
  simp [finishLocal,pop,init,Bind.bind,Except.bind,Pure.pure,Except.pure,Theseus.checked]

theorem leave : (memory m id x).leave = pushed (padded m 1) x := by
  simp [memory,pushed,Dynamic.install,Memory.leave,Memory.expire,Memory.retire,place,filled,reserved,
    Array.setIfInBounds,Array.set_push,Array.getElem?_push,padded,Object.holes]
  intro impossible; omega

theorem endLocal : To p (.live (.leave :: k) vs (memory m id x))
    (.live k vs (pushed (padded m 1) x)) := by
  rw [← leave (id := id)]
  apply To.leave
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,memory,pushed,Dynamic.install,place,empty]

theorem prior (id : String) (x : Int) {n : Nat} (lt : n < m.blocks.size) :
    (memory m id x).blocks[n]? = m.blocks[n]? := by
  simp [memory,pushed,Dynamic.install,place,Array.getElem?_push,Nat.ne_of_lt lt,
    Nat.ne_of_lt (Nat.lt_succ_of_lt lt)]

theorem rt (id : String) (x : Int) (r : m.constantFloor = none) :
    (memory m id x).constantFloor = none := PointerLocal.runtime id (filled id .int (fresh m)) r

theorem slot (h : Slot m a b g t .live v) :
    Slot (memory m id x) a b g t .live v :=
  h.transport (prior _ _ (Array.getElem?_eq_some_iff.mp h.present).choose) (rt _ _ h.runtime)

theorem commute (h : Slot m a b g t .live v) :
    put (memory m id x) a b w = memory (put m a b w) id x := by
  have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
  simp [memory,pushed,Dynamic.install,put,place,addr,fresh,Array.setIfInBounds,Array.set_push,
    lt,Nat.lt_succ_of_lt lt,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt)]

theorem drop (h : Disposable m false .int 1 q)
    (read : Eval p e (memory m id x) (.ptr (baseAddress q)) (memory m id x)) :
    Exec p (.eval (.deleteObj i false e)) (memory m id x) (memory (dropped m q) id x) := by
  have path := Exec.discard ((h.transport (fun _ _ lt => prior id x lt)).eval (i := i)
    (fun _ => rfl) read)
  have eq : dropped (memory m id x) q = memory (dropped m q) id x := by
    cases q with
    | none => rfl
    | some n =>
      obtain ⟨_,ok,_⟩ := h n rfl
      have lt := (Array.getElem?_eq_some_iff.mp ok.present).choose
      simp [memory,pushed,Dynamic.install,dropped,Dynamic.released,place,addr,fresh,
        Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt)]
  rwa [eq] at path

theorem read (nz : m.blocks.size ≠ 0) (time : m.constantFloor = none) :
    Eval p (.cast i "LValueToRValue" (.var j id))
      (memory m id x) (.ptr (fresh m)) (memory m id x) := by
  have name : (memory m id x).lookup id = .ok (.loc (addr m)) := by
    simp [memory,pushed,Dynamic.install,place,Memory.lookup,List.lookup]
    rfl
  have own : Slot (memory m id x) (addr m) (filled id .int (fresh m)) 0 (.ptr .int)
      .live (.ptr (fresh m)) := by
    refine ⟨nz,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt id x time⟩
    simp [memory,pushed,Dynamic.install,place,addr,Array.getElem?_push]
  exact eval_read (Eval.var name) own (by intro e; cases e)

abbrev base (m : Memory) (cls : String) (a : Addr) (input : String) (x : Int) :=
  frame cls a (.val input x) m

theorem valSlot (time : m.constantFloor = none) :
    Slot (base m cls a input x) ⟨m.blocks.size+1,0⟩ (param .int (.num x)) 0 .int .live (.num x) := by
  refine ⟨by simp,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,?_⟩
  · simp only [base,frame,Arg.attach,Array.getElem?_push,Array.size_push,↓reduceIte]
  · simpa [base,frame,Memory.constantFloor,scope,List.findSome?] using time

theorem selfSlot (nz : m.blocks.size ≠ 0) (time : m.constantFloor = none) :
    Slot (base m cls a input x) ⟨m.blocks.size,0⟩ (self cls a) 0 (.ptr (.record cls)) .live (.ptr a) := by
  refine ⟨nz,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,?_⟩
  · simp [base,frame,Arg.attach,Array.getElem?_push]
  · simpa [base,frame,Memory.constantFloor,scope,List.findSome?] using time

theorem finish :
    (pushed (padded (base m cls a input x) 1) x).leave = pushed (padded m 3) x := by
  let bs := ((((m.blocks.push (some (self cls a))).push (some (param .int (.num x)))).push none).push
    (some (scalar x)))
  change release (release ⟨bs,m.scopes⟩ (m.blocks.size+1)) m.blocks.size = _
  have second : bs[m.blocks.size+1]? = some (some (param .int (.num x))) := by
    simp only [bs,Array.getElem?_push,Array.size_push,↓reduceIte,Nat.ne_of_lt (Nat.lt_succ_self _),
      Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))]
  rw [release_param (m := ⟨bs,m.scopes⟩) second]
  have first : (bs.setIfInBounds (m.blocks.size+1) none)[m.blocks.size]? =
      some (some (self cls a)) := by
    simp [bs,Array.getElem?_push]; repeat' first | rfl | omega | split
  rw [release_param (t := .ptr (.record cls)) (v := .ptr a) first]
  simp [pushed,Dynamic.install,padded,Object.holes,Array.setIfInBounds,Array.set_push,bs,show m.blocks.size < m.blocks.size+1+1 by omega,show m.blocks.size < m.blocks.size+1+1+1 by omega,show m.blocks.size < m.blocks.size+1+1+1+1 by omega]

end Transfer.Fresh

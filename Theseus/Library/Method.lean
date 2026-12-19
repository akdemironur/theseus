import Theseus.Logic.CounterAPI
import Theseus.Logic.IndexedRules
import Theseus.Logic.ReturnRules

/-! Direct member calls with a synthetic receiver and an optional integer
or integer reference parameter. Entry and return expose the exact storage
effect, including which parameters get a private block. No restriction on
the number of fields or on the receiver's record layout is needed here. -/

namespace Theseus.Library.Method
open Logic Logic.Indexed

inductive Arg where
  | none
  | val (id : String) (x : Int)
  | ref (id : String) (a : Addr)

namespace Arg

def params : Arg → List Param
  | .none => []
  | .val id _ => [⟨id,.int,false⟩]
  | .ref id _ => [⟨id,.int,true⟩]

def values : Arg → Stack
  | .none => []
  | .val _ x => [.num x]
  | .ref _ a => [.loc a]

def cost : Arg → Nat
  | .val .. => 2
  | _ => 1

def distinct : Arg → Prop
  | .none => True
  | .val id _ | .ref id _ => id ≠ "this"

def valid (m : Memory) : Arg → Prop
  | .ref _ a => ∃ b, m.element a = .ok b
  | _ => True

def names (n : Nat) : Arg → List (String × Addr)
  | .none => []
  | .val id _ => [(id,⟨n+1,0⟩)]
  | .ref id a => [(id,a)]

def owned (n : Nat) : Arg → List Nat
  | .val .. => [n+1]
  | _ => []

end Arg

def param (t : Ty) (v : Value) : Block :=
  {storage := .auto, size := 1, ty := some t, fill := .uninit
   cells := (∅ : Std.TreeMap Nat Value).insert 0 v}

def Arg.attach (bs : Object.StorageMap) : Arg → Object.StorageMap
  | .val _ x => bs.push (some (param .int (.num x)))
  | _ => bs

def self (cls : String) (a : Addr) := param (.ptr (.record cls)) (.ptr a)

def scope (arg : Arg) (n : Nat) : Scope :=
  {names := arg.names n ++ [("this",⟨n,0⟩)], owned := arg.owned n ++ [n]}

def frame (cls : String) (a : Addr) (arg : Arg) (m : Memory) : Memory :=
  ⟨arg.attach (m.blocks.push (some (self cls a))), scope arg m.blocks.size :: m.scopes⟩

abbrev body (cls : String) (a : Addr) (arg : Arg) (m : Memory) :=
  (frame cls a arg m).enter

variable {m : Memory} {cls fn : String} {a d : Addr} {arg : Arg}
    {p : Program} {k : Code} {i : Info} {vs : Stack} {code : Stmt} {result : Ty}

theorem prior {j : Nat} (lt : j < m.blocks.size) :
    (body cls a arg m).blocks[j]? = m.blocks[j]? := by
  cases arg <;> simp only [body,frame,Memory.enter,Arg.attach,Array.getElem?_push,Array.size_push]
  all_goals repeat' first | rfl | omega | split

theorem runtime (ok : m.constantFloor = none) : (body cls a arg m).constantFloor = none := by
  simpa [body,frame,Memory.enter,Memory.constantFloor,scope] using ok

theorem slot {b : Block} {g : Nat} {t : Ty} {w : Value} (h : Slot m d b g t .live w) :
    Slot (body cls a arg m) d b g t .live w :=
  h.transport (prior (Array.getElem?_eq_some_iff.mp h.present).choose) (runtime h.runtime)

theorem put_body {b : Block} {g : Nat} {t : Ty} {w z : Value} (h : Slot m d b g t .live w) :
    put (body cls a arg m) d b z = body cls a arg (put m d b z) := by
  have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
  have lt' : d.block < m.blocks.size + 1 := by omega
  have lt'' : d.block < m.blocks.size + 1 + 1 := by omega
  cases arg <;> simp [put,body,frame,Memory.enter,Arg.attach,Array.setIfInBounds,
    Array.set_push,lt,lt',lt'']

theorem receiver (distinct : arg.distinct) (nz : m.blocks.size ≠ 0) :
    let localMem := body cls a arg m
    ∃ t, localMem.lookup "this" = .ok (.loc t) ∧ localMem.load (.loc t) = .ok (.ptr a) := by
  intro localMem
  refine ⟨⟨m.blocks.size,0⟩,?_,?_⟩
  · cases arg <;> simp only [Arg.distinct] at distinct
    · rfl
    all_goals
      simp [localMem,frame,scope,Arg.names,Memory.enter,Memory.lookup,List.findSome?,List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm distinct)]
      rfl
  · have h : localMem.blocks[m.blocks.size]? = some (some (self cls a)) := by
      cases arg <;> simp [localMem,frame,Memory.enter,Arg.attach,Array.getElem?_push]
    simp only [Memory.load,Memory.element,Memory.storageAt,nz,h,↓reduceIte]
    rfl

theorem val {id : String} {x : Int} {j : Info} (ok : m.constantFloor = none) :
    let localMem := body cls a (.val id x) m
    Eval p (.cast i "LValueToRValue" (.var j id)) localMem (.num x) localMem := by
  intro localMem
  let d : Addr := ⟨m.blocks.size+1,0⟩
  have name : localMem.lookup id = .ok (.loc d) := by
    simp [localMem,frame,scope,Arg.names,Memory.enter,Memory.lookup,List.findSome?,List.lookup,d]
    rfl
  have h : Slot localMem d (param .int (.num x)) 0 .int .live (.num x) :=
    ⟨by simp [d], by simp only [d,localMem,frame,Arg.attach,Memory.enter,
        Array.getElem?_push,Array.size_push,↓reduceIte],
     Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime ok⟩
  exact eval_read (Eval.var name) h (by intro e; cases e)

theorem ref {id : String} : (body cls a (.ref id d) m).lookup id = .ok (.loc d) := by
  simp [body,frame,scope,Arg.names,Memory.enter,Memory.lookup,List.findSome?,List.lookup]
  rfl

private theorem bind (room : m.blocks.size + arg.cost ≤ 2^31) (valid : arg.valid m) :
    (((⟨"this",.ptr (.record cls),false⟩ :: arg.params).zip (.ptr a :: arg.values)).foldlM
      (fun m (x,v) => bindParam m x v) m.enter) = .ok (frame cls a arg m) := by
  let once := frame cls a .none m
  have bound : ¬ m.enter.blocks.size ≥ 2^31 := by
    change ¬ m.blocks.size ≥ 2^31
    cases arg <;> simp [Arg.cost] at room <;> omega
  have first : bindParam m.enter ⟨"this",.ptr (.record cls),false⟩ (.ptr a) = .ok once := by
    simp [bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  cases arg with
  | none => simp [Arg.params,Arg.values,List.foldlM,first,Bind.bind,Except.bind]; rfl
  | val id x =>
    have size : once.blocks.size = m.blocks.size+1 := by simp [once,frame,Arg.attach]
    have next : ¬ once.blocks.size ≥ 2^31 := by simp [Arg.cost] at room; omega
    simp only [Arg.params,Arg.values,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,first,Bind.bind,Except.bind]
    simp [bindParam,Memory.bind,Memory.reserve,next,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  | ref id d =>
    obtain ⟨b,h⟩ := valid
    have el : once.element d = .ok b := by
      unfold Memory.element Memory.storageAt at h ⊢
      cases hd : m.blocks[d.block]? with
      | none => by_cases z : d.block = 0 <;> simp [hd,z] at h
      | some v =>
        have lt := (Array.getElem?_eq_some_iff.mp hd).choose
        rw [show once.blocks[d.block]? = m.blocks[d.block]? from prior (arg := .none) lt]
        exact h
    simp only [Arg.params,Arg.values,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,first,Bind.bind,Except.bind]
    simp [bindParam,Memory.bind,el,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl

theorem enter {order : List Nat} {args : Stack}
    (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,⟨"this",.ptr (.record cls),false⟩ :: arg.params,result,code,false⟩)
    (phase : Object.Ordinary k) (ok : m.constantFloor = none)
    (room : m.blocks.size + arg.cost ≤ 2^31) (valid : arg.valid m)
    (root : m.mostDerived (.ptr a) = .ok (.loc a))
    (check : m.checkCall (.loc a) = .ok ()) (className : m.recordName (.ptr a) = .ok cls)
    (hd : gather order args = (.ptr a :: arg.values,vs)) :
    To p (.live (.invoke i fn order :: k) args m)
      (.live (.exec code :: .endCall fn result :: k) vs (frame cls a arg m)) := by
  have method : isMethod p fn = true := by simp [isMethod,defn]
  have runtime : m.inConstant = false := by simp [Memory.inConstant,ok]
  have count : arg.params.length = arg.values.length := by cases arg <;> rfl
  have enter : enterFunction p fn (.ptr a :: arg.values) k vs m =
      .ok (.live (.exec code :: .endCall fn result :: k) vs (frame cls a arg m)) := by
    simp only [enterFunction,defn,runtime,className,List.length_cons,count,beq_self_eq_true,
      bind (cls := cls) (a := a) room valid,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  refine Segment.one ?_ rfl
  change [(dispatch p (.invoke i fn order) k args m).2] = _
  simp [dispatch,plain,invoke,hd,method,enter,checked,pop,root,phase m (.loc a),check,
    Bind.bind,Except.bind]

/-- A by-value scalar parameter contains no owned subobjects. -/
def release (m : Memory) (j : Nat) : Memory :=
  match m.blocks[j]? with
  | some (some {storage := .member, ..}) => m
  | _ => m.expire j

theorem release_param {j : Nat} {t : Ty} {v : Value}
    (atParam : m.blocks[j]? = some (some (param t v))) :
    release m j = {m with blocks := m.blocks.setIfInBounds j none} := by
  have lt := (Array.getElem?_eq_some_iff.mp atParam).choose
  simp only [release,atParam,param]
  unfold Memory.expire
  cases size : m.blocks.size with
  | zero => omega
  | succ n => simp [Memory.retire,atParam,param]

theorem leave :
    To p (.live (.leave :: k) vs (frame cls a arg m))
      (.live k vs ⟨Object.holes m.blocks arg.cost,m.scopes⟩) := by
  have expired : (frame cls a arg m).leave = ⟨Object.holes m.blocks arg.cost,m.scopes⟩ := by
    cases arg with
    | none | ref =>
      change release ⟨m.blocks.push (some (self cls a)),m.scopes⟩ m.blocks.size = _
      rw [release_param (t := .ptr (.record cls)) (v := .ptr a) (by simp [self])]
      simp [Arg.cost,Object.holes,Array.setIfInBounds,Array.set_push]
    | val id x =>
      let bs := (m.blocks.push (some (self cls a))).push (some (param .int (.num x)))
      change release (release ⟨bs,m.scopes⟩ (m.blocks.size+1)) m.blocks.size = _
      have second : bs[m.blocks.size+1]? = some (some (param .int (.num x))) := by
        simp only [bs,Array.getElem?_push,Array.size_push,↓reduceIte]
      rw [release_param (m := ⟨bs,m.scopes⟩) second]
      have first : (bs.setIfInBounds (m.blocks.size+1) none)[m.blocks.size]? =
          some (some (self cls a)) := by
        simp [bs,Array.getElem?_push]
      rw [release_param (t := .ptr (.record cls)) (v := .ptr a) first]
      simp [Arg.cost,Object.holes,Array.setIfInBounds,Array.set_push,bs]
      omega
  rw [← expired]
  apply To.leave
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,frame,scope,empty]

end Theseus.Library.Method

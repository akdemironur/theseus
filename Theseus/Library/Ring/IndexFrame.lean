import Theseus.Library.Ring.LinkedObservers
import Theseus.Logic.WordSegment

/-! Parameter storage for indexed access and normalization. The
unsigned index and the receiver occupy private slots. When an empty
tag is passed by value the actual object is bound in the callee
and destroyed by full-expression cleanup in the caller. -/
namespace Theseus.Library.Ring.IndexFrame
open Logic Logic.Indexed

def tagName := "std::integral_constant<bool, false>"

def params (id : String) (tag : Option Addr) : List Param :=
  ⟨"this",.ptr (.record ringName),false⟩ :: ⟨id,.ulong,false⟩ ::
    match tag with
    | none => []
    | some _ => [⟨"d13",.record tagName,false⟩]

def values (a : Addr) (n : Nat) (tag : Option Addr) : Stack :=
  .ptr a :: .num n ::
    match tag with
    | none => []
    | some d => [.loc d]

def valid (m : Memory) (tag : Option Addr) : Prop :=
  match tag with
  | none => True
  | some d => ∃ b, m.element d = .ok b

def scope (id : String) (tag : Option Addr) (j : Nat) : Scope :=
  {names := (match tag with | none => [] | some d => [("d13",d)]) ++
    [(id,⟨j+1,0⟩),("this",⟨j,0⟩)], owned := [j+1,j]}

def frame (m : Memory) (a : Addr) (id : String) (n : Nat) (tag : Option Addr) : Memory :=
  ⟨(m.blocks.push (some (Method.self ringName a))).push (some (Method.param .ulong (.num n))),
    scope id tag m.blocks.size :: m.scopes⟩

abbrev body (m : Memory) (a : Addr) (id : String) (n : Nat) (tag : Option Addr) :=
  (frame m a id n tag).enter

variable {m : Memory} {a : Addr} {id fn : String} {n : Nat} {tag : Option Addr}
  {p : Program} {b : Block} {i : Info} {k : Code} {vs stack : Stack} {order : List Nat}
  {e : Expr} {result : Ty}

theorem prior {j : Nat} (lt : j < m.blocks.size) :
    (frame m a id n tag).blocks[j]? = m.blocks[j]? := by
  simp [frame,Array.getElem?_push,Nat.ne_of_lt lt,Nat.ne_of_lt (Nat.lt_succ_of_lt lt)]

theorem runtime (rt : m.constantFloor = none) :
    (body m a id n tag).constantFloor = none := by
  simpa [body,frame,Memory.enter,Memory.constantFloor,scope] using rt

theorem inside (h : Receiver m a b ringName) :
    Receiver (body m a id n tag) a b ringName :=
  {h with
    present := (prior (a := a) (id := id) (n := n) (tag := tag)
      (Array.getElem?_eq_some_iff.mp h.present).choose).trans h.present
    runtime := runtime h.runtime }

theorem readIndex (rt : m.constantFloor = none) (other : id ≠ "d13") (site : String) :
    let mid := body m a id n tag
    Eval p (Source.readVar site id .ulong) mid (.num n) mid := by
  intro mid
  let d : Addr := ⟨m.blocks.size+1,0⟩
  have name : mid.lookup id = .ok (.loc d) := by
    cases tag <;> simp [mid,frame,scope,Memory.enter,Memory.lookup,List.findSome?,List.lookup,
      d,beq_eq_false_iff_ne.mpr other] <;> rfl
  have h : Slot mid d (Method.param .ulong (.num n)) 0 .ulong .live (.num n) :=
    ⟨by simp [d], by simp only [d,mid,frame,Memory.enter,Array.getElem?_push,
        Array.size_push,↓reduceIte],
     Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime rt⟩
  exact eval_read (Eval.var name) h (by intro eq; cases eq)

theorem readThis (h : Receiver m a b ringName) (other : id ≠ "this") (site : String) :
    let mid := body m a id n tag
    Eval p (Source.readVar site "this" (.ptr (.record ringName))) mid (.ptr a) mid := by
  intro mid
  let d : Addr := ⟨m.blocks.size,0⟩
  have name : mid.lookup "this" = .ok (.loc d) := by
    cases tag <;> simp [mid,frame,scope,Memory.enter,Memory.lookup,List.findSome?,List.lookup,
      d,beq_eq_false_iff_ne.mpr (Ne.symm other)] <;> rfl
  have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
  have slot : Slot mid d (Method.self ringName a) 0 (.ptr (.record ringName)) .live (.ptr a) :=
    ⟨by change m.blocks.size ≠ 0; omega, by simp [d,mid,frame,Memory.enter,Array.getElem?_push],
     Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime h.runtime⟩
  exact eval_read (Eval.var name) slot (by intro eq; cases eq)

theorem readWord {name : String} {v : Nat}
    (h : Receiver m a b ringName) (other : id ≠ "this")
    (field : Word m b name v) (site : String) :
    let mid := body m a id n tag
    Eval p (Source.read site name) mid (.num v) mid := by
  intro mid
  obtain ⟨f,d,c,g,hf,hd,slot⟩ := field
  have obj := inside (id := id) (n := n) (tag := tag) h
  have member : mid.member (.loc a) name = .ok (.loc d) := by
    simp [mid,Memory.member,obj.recordAt,hf,hd,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have live : Slot mid d c g .ulong .live (.num v) :=
    slot.transport (prior (a := a) (id := id) (n := n) (tag := tag)
      (Array.getElem?_eq_some_iff.mp slot.present).choose) obj.runtime
  exact eval_read (Eval.member (Eval.dereference (readThis h other site)
    obj.designate) member) live (by intro eq; cases eq)

private theorem bind (room : m.blocks.size + 2 ≤ 2^31) (ok : valid m tag) :
    ((params id tag).zip (values a n tag)).foldlM
      (fun m (x,v) => bindParam m x v) m.enter = .ok (frame m a id n tag) := by
  let once := Method.frame ringName a .none m
  let twice := frame m a id n none
  have bound : ¬ m.enter.blocks.size ≥ 2^31 := by
    change ¬ m.blocks.size ≥ 2^31
    omega
  have first : bindParam m.enter ⟨"this",.ptr (.record ringName),false⟩ (.ptr a) = .ok once := by
    simp [bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have size : once.blocks.size = m.blocks.size + 1 := by simp [once,Method.frame,Method.Arg.attach]
  have next : ¬ once.blocks.size ≥ 2^31 := by omega
  have second : bindParam once ⟨id,.ulong,false⟩ (.num n) = .ok twice := by
    simp [bindParam,Memory.bind,Memory.reserve,next,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  cases tag with
  | none =>
    simp only [params,values,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,
      List.foldlM_nil,first,second,Bind.bind,Except.bind]
    rfl
  | some d =>
    obtain ⟨c,el⟩ := ok
    have present : twice.element d = .ok c := by
      unfold Memory.element Memory.storageAt at el ⊢
      cases hd : m.blocks[d.block]? with
      | none => by_cases z : d.block = 0 <;> simp [hd,z] at el
      | some v =>
        rw [show twice.blocks[d.block]? = m.blocks[d.block]? from
          prior (Array.getElem?_eq_some_iff.mp hd).choose]
        exact el
    simp only [params,values,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,
      List.foldlM_nil,first,second,Bind.bind,Except.bind]
    simp [bindParam,Memory.bind,present,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl

theorem enter (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,params id tag,result,.seq [.block [.ret (some e)]],true⟩)
    (h : Receiver m a b ringName) (ok : valid m tag)
    (hd : gather order stack = (values a n tag,vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i fn order :: k) stack m)
      (.live (.exec (.ret (some e)) :: .leave :: .endCall fn result :: .barrier :: k)
        vs (body m a id n tag)) := by
  let code := Stmt.seq [.block [.ret (some e)]]
  have method : isMethod p fn = true := by simp [isMethod,defn,params]
  have invokeBody : enterFunction p fn (values a n tag) k vs m [] =
      .ok (.live (.exec code :: .endCall fn result :: .barrier :: k) vs (frame m a id n tag)) := by
    have runtime : m.inConstant = false := by simp [Memory.inConstant,h.runtime]
    have count : (params id tag).length = (values a n tag).length := by cases tag <;> rfl
    simp only [enterFunction,defn,runtime,count,beq_self_eq_true,bind (id := id)
      (a := a) (n := n) space ok,Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [params,values,h.recordName]
    rfl
  refine To.step (u := .live (.exec code :: .endCall fn result :: .barrier :: k)
    vs (frame m a id n tag)) ?_ rfl (Arguments.seq.trans Arguments.block)
  change [(dispatch p (.invoke i fn order) k stack m).2] = _
  unfold values at invokeBody
  simp [dispatch,plain,invoke,hd,method,invokeBody,checked,pop,h.mostDerived,phase _ _,h.checkCall,
    Bind.bind,Except.bind,values]

/-- Retiring a private parameter also works when nested calls have
appended temporary slots of their own. -/
theorem releaseTail (bs : Object.StorageMap) (scopes : List Scope) (t : Ty) (v : Value)
    (count : Nat) :
    Method.release ⟨Object.holes (bs.push (some (Method.param t v))) count,scopes⟩ bs.size =
      ⟨Object.holes bs (count+1),scopes⟩ := by
  let tail := bs.push (some (Method.param t v))
  have atEnd : (Object.holes tail count)[bs.size]? = some (some (Method.param t v)) :=
    (Object.holes_at (by simp [tail] : bs.size < tail.size) count).trans (by simp [tail])
  rw [Method.release_param (m := ⟨Object.holes tail count,scopes⟩) atEnd]
  suffices (Object.holes tail count).setIfInBounds bs.size none = Object.holes bs (count+1) by
    simp only [this]
  clear atEnd
  induction count with
  | zero => simp [Object.holes,tail,Array.setIfInBounds,Array.set_push]
  | succ n ih =>
    have lt : bs.size < (Object.holes tail n).size := by
      simp [Object.holes_size,tail]; omega
    rw [Object.holes,Object.holes]
    simpa [Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt] using
      congrArg (fun arr => arr.push none) ih

theorem leave (cost : Nat) :
    To p (.live (.leave :: k) vs (Method.padded (frame m a id n tag) cost))
      (.live k vs (Method.padded m (cost+2))) := by
  let bs := m.blocks.push (some (Method.self ringName a))
  have expired : (Method.padded (frame m a id n tag) cost).leave =
      Method.padded m (cost+2) := by
    change Method.release (Method.release
      ⟨Object.holes (bs.push (some (Method.param .ulong (.num n)))) cost,m.scopes⟩
        (m.blocks.size+1)) m.blocks.size = _
    rw [show m.blocks.size+1 = bs.size by simp [bs],releaseTail]
    exact releaseTail _ _ _ _ _
  rw [← expired]
  apply To.leave
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,Method.padded,frame,scope,empty]

theorem invoke_eval {word : Logic.Word} {cost : Nat} {v : Value}
    (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,params id tag,result,.seq [.block [.ret (some e)]],true⟩)
    (h : Receiver m a b ringName) (ok : valid m tag)
    (hd : gather order stack = (values a n tag,vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 2 ≤ 2^31)
    (eval : let tail := Instr.jump .ret :: .leave :: .endCall fn result :: .barrier :: k
      Segment p (.live (.eval e :: tail) vs (body m a id n tag))
        (.live tail (v :: vs) (Method.padded (body m a id n tag) cost)) word) :
    Segment p (.live (.invoke i fn order :: k) stack m)
      (.live k (v :: vs) (Method.padded m (cost+2))) word := by
  refine (enter plain defn h ok hd phase space).trans ?_
  refine Segment.lead (u := .live (.eval e :: .jump .ret :: .leave :: .endCall fn result ::
    .barrier :: k) vs (body m a id n tag)) rfl rfl (eval.follow ?_)
  refine (Arguments.jumpScope rfl).trans ?_
  refine Segment.lead (u := .live (.leave :: .barrier :: k) (v :: vs)
    (Method.padded (frame m a id n tag) cost)) rfl rfl ?_
  exact (leave cost).trans (Segment.one rfl rfl)

end Theseus.Library.Ring.IndexFrame

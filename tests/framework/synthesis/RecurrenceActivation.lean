import RecurrenceCases
import Theseus.Framework.MethodBlock
import Theseus.Library.ScalarExit
import Theseus.Library.Queue.ClientArray
import Theseus.Logic.RefParam

/-! One signed returning function with a single argument and two final
integer locals. The third owned scalar is either the value argument or
the first body local under a reference binding. -/
namespace Theseus.Tests.RecurrenceActivation
open Framework Framework.Recurrence Logic Logic.Indexed Library

variable {p : Program} {m bound out : Memory} {i : Info} {k : Code} {args vs : Stack}
  {order : List Nat} {v : Value} {name : String} {arg : Param} {ss : List Stmt}
  {z : Int} {W : Nat → Prop} {cost : Nat}

def tail (name : String) (k : Code) : Code := .leave :: .endCall name .int :: .barrier :: k

theorem invoke (defn : p.funcs.find? (·.name == name) = some ⟨name,[arg],.int,.block ss,true⟩)
    (free : arg.id ≠ "this") (direct : isVirtual name = false)
    (runtime : m.constantFloor = none) (binding : bindParam m.enter arg v = .ok bound)
    (given : gather order args = ([v],vs)) :
    To p (.live (.invoke i name order :: k) args m)
      (.live (ss.map Instr.exec ++ tail name k) vs bound.enter) := by
  have method : isMethod p name = false := by simp [isMethod,direct,defn,free]
  have rt : m.inConstant = false := by simp [Memory.inConstant,runtime]
  have call : enterFunction p name [v] k vs m = .ok
      (.live (.exec (.block ss) :: .endCall name .int :: .barrier :: k) vs bound) := by
    simp [enterFunction,defn,rt,free,List.foldlM,binding,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine To.step (u := .live (.exec (.block ss) :: .endCall name .int :: .barrier :: k) vs bound)
    ?_ rfl Arguments.block
  change [(dispatch p (.invoke i name order) k args m).2] = _
  simp [dispatch,direct,Theseus.invoke,given,method,defn,call,checked]

structure Base where
  first : Block
  localScope : Scope
  paramScope : Scope
  x : String
  y : String

structure Valid (a : Base) (m : Memory) : Prop where
  simple : ∃ t, ScalarExit.SimpleAs a.first t
  localQuiet : a.localScope.exits = []
  paramQuiet : a.paramScope.exits = []
  split : a.localScope.owned = [m.blocks.size] ∧ a.paramScope.owned = [] ∨
    a.localScope.owned = [] ∧ a.paramScope.owned = [m.blocks.size]

namespace Base
variable (a : Base) (m : Memory)

def firstSite : Automatic.Site :=
  ⟨a.x,m.blocks.push (some a.first),a.localScope,a.paramScope :: m.scopes⟩

def nextSite : Automatic.Site :=
  let s := a.firstSite m
  ⟨a.y,s.blocks.push (some (s.liveInt 0)),
    {s.scope with names := (a.x,s.addr) :: s.scope.names,
                  owned := s.blocks.size :: s.scope.owned},s.rest⟩

def entry := (a.nextSite m).install ((a.nextSite m).liveInt 0)

def locals : Slots := ⟨(a.firstSite m).addr,(a.nextSite m).addr,0,0⟩

@[simp] theorem size : (a.entry m).blocks.size = m.blocks.size + 3 := by
  simp [entry,nextSite,firstSite,Automatic.Site.install]

theorem prior {j : Nat} (lt : j < m.blocks.size) :
    (a.entry m).blocks[j]? = m.blocks[j]? := by
  simp [entry,nextSite,firstSite,Automatic.Site.install,Array.getElem?_push,show j ≠ m.blocks.size+2 by omega,
    show j ≠ m.blocks.size+1 by omega,Nat.ne_of_lt lt]

theorem one : (a.entry m).blocks[m.blocks.size]? = some (some a.first) := by
  simp only [entry,nextSite,firstSite,Automatic.Site.install,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | split | omega | contradiction

theorem two : (a.entry m).blocks[m.blocks.size+1]? = some (some ((a.firstSite m).liveInt 0)) := by
  simp only [entry,nextSite,firstSite,Automatic.Site.install,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | split | omega | contradiction

theorem three : (a.entry m).blocks[m.blocks.size+2]? = some (some ((a.nextSite m).liveInt 0)) := by
  simp only [entry,nextSite,firstSite,Automatic.Site.install,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | split | omega | contradiction

theorem lower {j : Nat} (hit : (a.locals m).writes j) : m.blocks.size < j := by
  simp only [Slots.writes,locals,firstSite,nextSite,Automatic.Site.addr,Array.size_push] at hit
  omega

variable {a m}

theorem setup (room : m.blocks.size + 3 ≤ 2^31) (px py : String) :
    Flow p [Automatic.Site.localInt a.x px 0,Automatic.Site.localInt a.y py 0]
      (a.firstSite m).before (a.entry m) := by
  have xsize : (a.firstSite m).blocks.size = m.blocks.size + 1 := Array.size_push _
  have ysize : (a.nextSite m).blocks.size = m.blocks.size + 2 := by
    simp [nextSite,firstSite]
  exact .next (Automatic.Site.declareInt (s := a.firstSite m) (by omega) (by omega)
    (by unfold Fits; decide)) (.one (Automatic.Site.declareInt (s := a.nextSite m)
      (by omega) (by omega) (by unfold Fits; decide)))

theorem live {w : Pair} (rt : (a.entry m).constantFloor = none)
    (x : (a.entry m).lookup w.x = .ok (.loc (a.locals m).counter))
    (y : (a.entry m).lookup w.y = .ok (.loc (a.locals m).total)) :
    (a.locals m).Live w RecurrenceCases.zero (a.entry m) := by
  have first : (a.locals m).counter.block = m.blocks.size+1 := Array.size_push _
  have second : (a.locals m).total.block = m.blocks.size+2 := by
    simp [locals,nextSite,firstSite,Automatic.Site.addr]
  refine ⟨fun eq => ?_,x,y,⟨(a.firstSite m).liveInt 0,by omega,?_,Nat.zero_lt_one,rfl,rfl,rfl,
    rfl,trivial,rt⟩,⟨(a.nextSite m).liveInt 0,by omega,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩⟩
  · rw [eq] at first; omega
  · rw [first]; exact a.two m
  · rw [second]; exact a.three m

end Base

def erase (bs : Array (Option Block)) (j : Nat) :=
  match bs[j]? with
  | some (some {storage := .member, ..}) => bs
  | _ => Memory.retire bs.size bs j

theorem eraseScalar {bs : Array (Option Block)} {j : Nat} {b : Block} {t : Ty}
    (present : bs[j]? = some (some b)) (simple : ScalarExit.SimpleAs b t) :
    erase bs j = bs.setIfInBounds j none := by
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  obtain ⟨⟨auto,whole,elements,pending,fields⟩,_⟩ := simple
  have retire : Memory.retire bs.size bs j = bs.setIfInBounds j none := by
    cases size : bs.size with
    | zero => omega
    | succ _ => simp [Memory.retire,present,whole,elements,pending,fields]
  cases b
  simp only at auto
  simp [erase,present,retire,auto]

private theorem leaveList {s : Scope} {sc : List Scope} (scope : out.scopes = s :: sc) :
    out.leave = ⟨s.owned.foldl erase out.blocks,sc⟩ := by
  rw [Memory.leave,scope]
  suffices ∀ (ids : List Nat) (bs : Array (Option Block)),
      ids.foldl (fun (mem : Memory) (id : Nat) =>
        match mem.blocks[id]? with
        | some (some {storage := .member,..}) => mem
        | _ => mem.expire id) ⟨bs,sc⟩ = (⟨ids.foldl erase bs,sc⟩ : Memory) from this _ _
  intro ids
  induction ids with
  | nil => intro; rfl
  | cons j ids ih =>
    intro bs
    rw [List.foldl_cons,List.foldl_cons,← ih]
    simp only [erase]
    split <;> rfl

private theorem quiet {s : Scope} {sc : List Scope} (scope : out.scopes = s :: sc)
    (no : s.exits = []) : out.actions = [] := by
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,scope,no,empty]

def done (m out : Memory) : Memory :=
  let j := m.blocks.size
  let bs := ((out.blocks.setIfInBounds (j+2) none).setIfInBounds (j+1) none).setIfInBounds j none
  ⟨bs,m.scopes⟩

theorem close {a : Base} (valid : Valid a m) (changes : Changes (a.entry m) out cost W) :
    To p (.live (.jump .ret :: tail name k) (.num z :: vs) out) (.live k (.num z :: vs) (done m out)) := by
  let j := m.blocks.size
  obtain ⟨u,one⟩ := changes.shape _ _ (a.one m)
  obtain ⟨v,two⟩ := changes.shape _ _ (a.two m)
  obtain ⟨w,three⟩ := changes.shape _ _ (a.three m)
  have last := eraseScalar three (t := .int) ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  let bs := out.blocks.setIfInBounds (j+2) none
  have next := eraseScalar (bs := bs) (j := j+1) ((Array.getElem?_setIfInBounds_ne
    (by omega : j+2 ≠ j+1)).trans two) (t := .int) ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  obtain ⟨t,simple⟩ := valid.simple
  have head := eraseScalar (bs := bs.setIfInBounds (j+1) none) (j := j)
    ((Array.getElem?_setIfInBounds_ne (by omega : j+1 ≠ j)).trans
      ((Array.getElem?_setIfInBounds_ne (by omega : j+2 ≠ j)).trans one)) (t := t) simple
  have scopes := changes.scopes
  let sc : Scope := {a.localScope with
    names := (a.y,(a.nextSite m).addr) :: (a.x,(a.firstSite m).addr) :: a.localScope.names
    owned := (j+2) :: (j+1) :: a.localScope.owned}
  have eq : out.scopes = sc :: a.paramScope :: m.scopes := by
    rw [scopes]
    simp only [Base.entry,Base.nextSite,Base.firstSite,Automatic.Site.install,Array.size_push,sc,j]
  have after := leaveList eq
  have post : out.leave.scopes = a.paramScope :: m.scopes := by rw [after]
  have endAt : out.leave.leave = done m out := by
    rw [leaveList post,after]
    have owned : sc.owned = (j+2) :: (j+1) :: a.localScope.owned := rfl
    rw [owned,List.foldl_cons,List.foldl_cons,last,next]
    rcases valid.split with ref | val
    · rw [ref.1,ref.2,List.foldl_cons,List.foldl_nil,List.foldl_nil,head]; rfl
    · rw [val.1,val.2,List.foldl_nil,List.foldl_cons,List.foldl_nil,head]; rfl
  rw [← endAt]
  refine (Arguments.jumpScope (quiet eq valid.localQuiet)).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.num z :: vs) out.leave) rfl rfl ?_
  exact (Arguments.leave (quiet post valid.paramQuiet)).trans (Segment.one rfl rfl)

theorem prior {j : Nat} (lt : j < m.blocks.size) :
    (done m out).blocks[j]? = out.blocks[j]? := by
  simp only [done,Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size ≠ j),
    Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+1 ≠ j),
    Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+2 ≠ j)]

theorem frame {a : Base} {U : Nat → Prop} (changes : Changes (a.entry m) out cost W)
    (before : ∀ j, j < m.blocks.size → W j → U j) :
    Changes m (done m out) (3+cost) U := by
  have size : out.blocks.size = m.blocks.size + 3 + cost := changes.size.trans (by rw [a.size])
  have priorOld : ∀ j, j < m.blocks.size → (a.entry m).blocks[j]? = m.blocks[j]? :=
    fun _ lt => a.prior _ lt
  refine ⟨rfl,by simp [done,size,Nat.add_assoc],?_,?_,?_,?_⟩
  · intro j lo hi
    simp only [done,Array.size_setIfInBounds] at hi
    by_cases fresh : j < m.blocks.size + 3
    · have ids : j = m.blocks.size ∨ j = m.blocks.size+1 ∨ j = m.blocks.size+2 := by omega
      rcases ids with rfl|rfl|rfl <;> simp [done,hi]
    · have retired := changes.retired j (by rw [a.size]; omega) hi
      simp only [done,Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size ≠ j),
        Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+1 ≠ j),
        Array.getElem?_setIfInBounds_ne (by omega : m.blocks.size+2 ≠ j),retired]
  · intro j dead
    have lt := (Array.getElem?_eq_some_iff.mp dead).choose
    exact (prior lt).trans (changes.dead _ ((priorOld j lt).trans dead))
  · intro j b present
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    rw [prior lt]
    exact changes.shape _ _ ((priorOld j lt).trans present)
  · intro j lt no
    exact (prior lt).trans ((changes.same j (by rw [a.size]; omega)
      (fun w => no (before j lt w))).trans (priorOld _ lt))

end Theseus.Tests.RecurrenceActivation

import Theseus.Framework.Join
import Theseus.Library.Mini.ClientObserve

/-! Open client of the public MiniVector reserve and size methods. It
    saves a borrow, requests a checked capacity with enough credits,
    then observes the size. Successful publication preserves values but
    destroys the old allocation, so keep the alternative through size. -/
noncomputable section
namespace IteratorJoin
open Theseus Framework Logic Logic.Indexed Library Library.Mini Iris Iris.BI
local bi (IProp CppGF)

structure Input where
  m : Memory
  s : Mini.Site
  q : Mini.State
  b : Budget
  n : Nat
  id : String
  atReserve : String
  atArg : String
  atSize : String

structure Assumptions (c : Caller.Views) (a : Input) (k : Code) : Prop where
  live : c.v.live a.s a.q a.m
  plan : c.pv.live a.q.plan a.m
  legal : a.b.Legal
  reserved : a.m.blocks[0]? = some none
  named : a.m.lookup a.id = .ok (.loc a.s.loc)
  limit : a.n ≤ Mini.limit
  allocation : a.b.allocations ≠ 0
  enough : Grow.Enough (a.b.spend .allocation) (Grow.count a.q none)
  room : a.m.blocks.size+9*a.q.size+26 ≤ 2^31
  ordinary : Object.Ordinary k
  safe : ∀ j, escapesCleanup (Catch.object j) k = false

structure Result where
  q : Mini.State
  b : Budget

def cost (a : Input) (grew : Bool) := if grew then 19+9*a.q.size else 2
def events (a : Input) (grew : Bool) :=
  if grew then Grow.completedEvents (Method.padded a.m 2) a.q.items else []

inductive Effect (a : Input) (out : Memory) : Bool → Result → Prop
  | kept (small : a.n ≤ a.q.cap) (same : out = Method.padded a.m 2) :
      Effect a out false ⟨a.q,a.b⟩
  | published {q : Mini.State} {paid : Budget} (large : a.q.cap < a.n)
      (charges : Copy.Passed (a.b.spend .allocation) q.size paid)
      (contents : q.contents = a.q.contents) (capacity : q.cap = a.n)
      (change : Grow.Completed a.m out a.s a.q q (cost a true)) :
      Effect a out true ⟨q,counted paid a.q.items⟩

structure Ready (c : Caller.Views) (a : Input) (grew : Bool) (r : Result) (out : Memory) : Prop where
  vector : c.v.live a.s r.q out
  plan : c.pv.live r.q.plan out
  name : out.lookup a.id = .ok (.loc a.s.loc)
  size : r.q.size = a.q.size
  once : (events a grew).Nodup
  effect : Effect a out grew r

def common (a : Input) (k : Code) :=
  Instr.drop :: .eval (Caller.getter a.id sizeName a.atSize) :: k

def site (c : Caller.Views) (γ : GName) (a : Input) (k : Code) (vs : Stack) : Join.Site where
  code := common a k
  stack := vs
  exit := .value .unit
  data := fun _ => Result
  cost := fun b _ => cost a b
  events := fun b _ => events a b
  valid := Ready c a
  own := fun _ r => usingPlan c.v c.pv γ a.s r.q r.b

def input (a : Input) (k : Code) (vs : Stack) :=
  State.live (.exec (Caller.modify a.id reserveName a.atReserve (Caller.lit a.atArg a.n)) ::
    .eval (Caller.getter a.id sizeName a.atSize) :: k) vs a.m

def own (c : Caller.Views) (γ : GName) (a : Input) := usingPlan c.v c.pv γ a.s a.q a.b

variable {c : Caller.Views} {p : Program} {a : Input} {k : Code} {vs : Stack}
    {m out : Memory} {γ : GName} {tag : Bool} {r : Result}

theorem invoke (spec : Caller.Spec p c) (h : Assumptions c a k) :
    Rule γ p (input a k vs) a.m (own c γ a) (common a k) vs
      (Reserve.post c.v c.pv γ a.m a.s a.q a.b a.n) := by
  have receiver : Eval p (Caller.mutable a.id a.atReserve) a.m (.ptr a.s.loc) a.m :=
    Object.addressOf (Eval.var h.named) (c.v.address h.live)
  have arg : Eval p (Caller.lit a.atArg a.n) a.m (.num a.n) a.m :=
    Caller.literal (by have := h.limit; unfold Fits Mini.limit at *; omega)
  have first : To p (input a k vs)
      (.live (.eval (.call (Caller.value .void a.atReserve) reserveName
        [Caller.mutable a.id a.atReserve,Caller.lit a.atArg a.n]) :: common a k) vs a.m) :=
    Segment.one rfl rfl
  intro hist Φ F next
  apply first.wp
  apply wp_call2 receiver arg
  intro order stack gather
  exact spec.reserve (γ:=γ) (k:=common a k) (vs:=vs) h.live h.plan h.legal h.reserved
    (by have := h.limit; unfold Fits Mini.limit at *; omega)
    (fun _ _ => h.ordinary _ _) (fun j => h.safe j) h.room (Caller.value .void a.atReserve) order stack gather hist Φ F next


theorem kept (spec : Caller.Spec p c) (h : Assumptions c a k) (small : ¬a.q.cap < a.n) :
    Join.Edge (site c γ a k vs) false γ p (input a k vs) a.m (own c γ a) := by
  have run := invoke (γ:=γ) (vs:=vs) spec h
  have limit := h.limit
  rw [Reserve.post,ite_eq_right (by omega),ite_eq_right (by omega)] at run
  refine Rule.consequence run (by iintro H;iexact H) ?_
  intro e out w
  unfold Reserve.unchanged Join.Site.arm
  iintro ⟨%facts,A⟩
  obtain ⟨rfl,rfl,rfl,live,plan⟩ := facts
  iexists (⟨a.q,a.b⟩ : Result)
  simp only [site]
  iframe A
  ipureintro
  refine ⟨rfl,rfl,?_,live,plan,h.named,rfl,.nil,.kept (by omega) rfl⟩
  simp [Method.padded,Object.holes_size,cost]

theorem grown (spec : Caller.Spec p c) (h : Assumptions c a k) (large : a.q.cap < a.n) :
    Join.Edge (site c γ a k vs) true γ p (input a k vs) a.m (own c γ a) := by
  have run := invoke (γ:=γ) (vs:=vs) spec h
  have limit := h.limit
  rw [Reserve.post,ite_eq_right (by omega),ite_eq_left (by omega),Grow.post,
    ite_eq_right h.allocation,ite_eq_left h.enough,Int.toNat_natCast] at run
  refine Rule.consequence run (by iintro H;iexact H) ?_
  intro e out w
  unfold Grow.completed Join.Site.arm
  iintro ⟨%q,%paid,%facts,A⟩
  obtain ⟨rfl,rfl,once,bill,len,contents,cap,change,live,plan⟩ := facts
  have len' : q.size = a.q.size := len
  have price : 2+(17+7*q.size+2*a.q.size) = cost a true := by simp [cost]; omega
  rw [price] at change
  have name : out.lookup a.id = .ok (.loc a.s.loc) := by
    simpa only [Memory.lookup,change.effect.scopes] using h.named
  iexists (⟨q,counted paid a.q.items⟩ : Result)
  simp only [site]
  iframe A
  ipureintro
  refine ⟨rfl,rfl,change.effect.size,live,plan,name,len',once,
    .published large bill ?_ cap change⟩
  simpa [Grow.desired,Mini.values] using contents


structure Observed (c : Caller.Views) (a : Input) (tag : Bool) (r : Result)
    (mid out : Memory) (e : Exit) (w : Word) : Prop where
  exit : e = .value (.num a.q.size)
  history : w = events a tag
  cut : Ready c a tag r mid
  charge : mid.blocks.size = a.m.blocks.size + cost a tag
  observer : Caller.Quiet mid out 1
  vector : c.v.live a.s r.q out
  plan : c.pv.live r.q.plan out

def result (c : Caller.Views) (γ : GName) (a : Input) : Ensures := fun e out w =>
  iprop(∃ tag : Bool, ∃ r : Result, ∃ mid : Memory,
    ⌜Observed c a tag r mid out e w⌝ ∗ usingPlan c.v c.pv γ a.s r.q r.b)

/-- No branch split is needed to read size. Neither direct memory access
    nor the old borrowed identity is used to prove the shared tail. -/
theorem readSize (spec : Caller.Spec p c) (h : Assumptions c a k)
    (price : m.blocks.size = a.m.blocks.size + cost a tag) (ready : Ready c a tag r m) :
    Rule γ p (.live (common a k) (.unit :: vs) m) m (usingPlan c.v c.pv γ a.s r.q r.b)
      k vs (fun e out w => result c γ a e out (events a tag ++ w)) := by
  have room : m.blocks.size + 1 ≤ 2^31 := by
    have := h.room
    unfold cost at price
    split at price <;> omega
  have start : To p (.live (common a k) (.unit :: vs) m)
      (.live (.eval (Caller.getter a.id sizeName a.atSize) :: k) vs m) := Segment.one rfl rfl
  intro hist Φ R next
  apply start.wp
  apply Caller.Observation.size (b:=r.b) spec ready.name (Changes.refl m _) ready.vector ready.plan
    h.ordinary room
  intro out current plan quiet
  iintro ⟨W,A,F⟩
  have done := next (.value (.num r.q.size)) out []
  simp only [resume,List.append_nil] at done
  iapply done
  unfold result
  iframe W F
  iexists tag,r,m
  iframe A
  ipureintro
  exact ⟨by rw [ready.size],rfl,ready,price,quiet,current,plan⟩

theorem joined (spec : Caller.Spec p c) (h : Assumptions c a k) :
    Rule γ p (input a k vs) a.m (own c γ a) k vs (result c γ a) :=
  Join.split (a.q.cap < a.n) (grown spec h) (kept spec h)
    (fun _ _ _ price atSite => readSize spec h price atSite)

#print axioms joined
end IteratorJoin

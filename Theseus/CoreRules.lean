import Theseus.Ledger
import Theseus.Explore
import Theseus.Run

/-! Local verification conditions. A region can be open at a cutpoint.
Assertions concern a single control stack, store and ghost state. A label
may describe infinitely many configurations. Rank is internal to the
derivation, with no execution budget supplied by the caller. -/
namespace Theseus.CoreLife
open Ledger

structure Checks where
  site : Book → State → Bool
  edit : State → State → Bool

structure Point where
  state : State
  book : Book

def start (p : Program) : Point := ⟨initial p, empty⟩

def Point.ok (c : Checks) (x : Point) : Bool :=
  c.site x.book x.state && valid x.book x.state

def Point.next (c : Checks) (x : Point) (t : State) : Option Point := do
  guard (c.edit x.state t)
  let b ← update x.book x.state t
  return ⟨t,b⟩

variable {c : Checks} {p : Program} {x y z : Point} {s t : State} {n : Nat}

theorem next_iff : x.next c t = some y ↔
    c.edit x.state t = true ∧ update x.book x.state t = some y.book ∧ y.state = t := by
  cases y
  cases h : c.edit x.state t <;> cases a : update x.book x.state t <;>
    simp [Point.next, guard, h, a, Option.bind, failure, eq_comm, and_comm]

abbrev Assertion := Point → Nat → Prop

def Local (c : Checks) (p : Program) (exit : Point → Prop) (A : Assertion) : Prop :=
  ∀ x n, A x n → x.ok c = true ∧
    ∀ t, Step p .all x.state t → ∃ y, x.next c t = some y ∧
      (exit y ∨ ∃ k < n, A y k)

/-- One assertion at each label, checked at entry and against every
outgoing edge. The exit assertion is the interface for composition. -/
def Region (c : Checks) (p : Program) (x : Point) (exit : Point → Prop) : Prop :=
  ∃ A : Assertion, (exit x ∨ ∃ n, A x n) ∧ Local c p exit A

abbrev To (c : Checks) (p : Program) (x y : Point) := Region c p x (· = y)
abbrev Closed (c : Checks) (p : Program) (x : Point) := Region c p x (fun _ => False)

variable {exit : Point → Prop}

theorem Region.cut (h : exit x) : Region c p x exit :=
  ⟨fun _ _ => False,.inl h,fun _ _ f => f.elim⟩

theorem To.thenRegion (a : To c p x y) (b : Region c p y exit) :
    Region c p x exit := by
  obtain ⟨A,entry,left⟩ := a
  obtain ⟨B,inB,right⟩ := b
  obtain ⟨m,hy⟩ : ∃ m, exit y ∨ ∃ k < m, B y k := by
    rcases inB with h | ⟨m,h⟩
    · exact ⟨0,.inl h⟩
    · exact ⟨m+1,.inr ⟨m,Nat.lt_succ_self m,h⟩⟩
  let I : Assertion := fun z n => B z n ∨ ∃ i, A z i ∧ n = m + i
  refine ⟨I,?_,?_⟩
  · rcases entry with rfl | ⟨i,h⟩
    · rcases hy with h | ⟨k,_,h⟩
      · exact .inl h
      · exact .inr ⟨k,.inl h⟩
    · exact .inr ⟨_,.inr ⟨i,h,rfl⟩⟩
  · rintro z n (h | ⟨i,h,rfl⟩)
    · obtain ⟨ok,next⟩ := right z n h
      refine ⟨ok,fun t st => ?_⟩
      obtain ⟨u,edge,rest⟩ := next _ st
      exact ⟨u,edge,rest.imp_right fun ⟨k,lt,bk⟩ => ⟨k,lt,.inl bk⟩⟩
    · obtain ⟨ok,next⟩ := left z i h
      refine ⟨ok,fun t st => ?_⟩
      obtain ⟨u,edge,rfl | ⟨k,lt,ak⟩⟩ := next _ st
      · exact ⟨_,edge,hy.imp_right fun ⟨k,lt,bk⟩ => ⟨k,by omega,.inl bk⟩⟩
      · exact ⟨_,edge,.inr ⟨m+k,by omega,.inr ⟨k,ak,rfl⟩⟩⟩

theorem To.trans (a : To c p x y) (b : To c p y z) : To c p x z := a.thenRegion b

/-- Generate one local obligation per permitted instruction successor.
Use its actual arity, including the alternatives of scalar regions. -/
def outgoing (p : Program) (s : State) := (successors p (choiceArity p s) s).1

theorem mem_outgoing : t ∈ outgoing p s ↔ Step p .all s t := by
  refine ⟨successors_sound _ _ _ _,successors_complete _ _ _ _ ?_⟩
  simp [successors, Nat.le_max_right]

def rule (c : Checks) (p : Program) (x : Point) (accept : Point → Bool) : Bool :=
  x.ok c && (outgoing p x.state).all fun t => (x.next c t).any accept

theorem rule_iff {accept : Point → Bool} : rule c p x accept = true ↔
    x.ok c = true ∧ ∀ t, Step p .all x.state t →
       ∃ y, x.next c t = some y ∧ accept y = true := by
  simp [rule,List.all_eq_true,mem_outgoing,Option.any_eq_true]

theorem Region.stop (ok : x.ok c = true) (fin : x.state = .final o) :
    Region c p x exit := by
  refine ⟨fun y _ => y = x,.inr ⟨0,rfl⟩,?_⟩
  rintro _ n rfl
  exact ⟨ok,fun t st => by rw [fin] at st; cases st⟩

theorem To.instruction (ok : x.ok c = true) (only : outgoing p x.state = [y.state])
    (next : x.next c y.state = some y) : To c p x y := by
  refine ⟨fun u _ => u = x,.inr ⟨0,rfl⟩,?_⟩
  rintro _ n rfl
  refine ⟨ok,fun t st => ?_⟩
  have h := mem_outgoing.mpr st
  rw [only] at h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨_,next,.inl rfl⟩

/-- Pointwise assertion preservation forgets rank. It is independent
of the argument for accessibility below. -/
def Stable (c : Checks) (p : Program) (I : Point → Prop) : Prop :=
  ∀ x, I x → x.ok c = true ∧
    ∀ t, Step p .all x.state t → ∃ y, x.next c t = some y ∧ I y

theorem Closed.stable (h : Closed c p x) :
    ∃ I, I x ∧ Stable c p I := by
  obtain ⟨A,entry,edges⟩ := h
  refine ⟨fun y => ∃ k, A y k,entry.resolve_left id,?_⟩
  rintro y ⟨k,hy⟩
  obtain ⟨ok,next⟩ := edges y k hy
  refine ⟨ok,fun t st => ?_⟩
  obtain ⟨z,edge,hz⟩ := next _ st
  obtain ⟨i,_,hi⟩ := hz.resolve_left id
  exact ⟨z,edge,i,hi⟩

theorem Closed.terminates (h : Closed c p x) :
    Acc (fun t s => Step p .all s t) x.state := by
  obtain ⟨A,entry,edges⟩ := h
  obtain ⟨n,hx⟩ := entry.resolve_left id
  clear entry
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    refine .intro _ fun t st => ?_
    obtain ⟨y,edge,rest⟩ := (edges x n hx).2 t st
    obtain ⟨k,lt,hy⟩ := rest.resolve_left id
    rw [← (next_iff.mp edge).2.2]
    exact ih k lt hy

/-- Combine a finite family of charts by disjunction. A branch need
not return to the same point or even return normally. -/
private theorem merge {xs : List State}
    (hs : ∀ t ∈ xs, ∃ y, x.next c t = some y ∧ Region c p y exit) :
    ∃ A : Assertion, Local c p exit A ∧ ∃ n, ∀ t ∈ xs, ∃ y,
      x.next c t = some y ∧ (exit y ∨ ∃ i < n, A y i) := by
  induction xs with
  | nil => exact ⟨fun _ _ => False,fun _ _ h => h.elim,0,by simp⟩
  | cons t ts ih =>
    obtain ⟨y,edge,A,entry,left⟩ := hs t List.mem_cons_self
    obtain ⟨B,right,n,others⟩ := ih (fun u mem => hs u (.tail _ mem))
    obtain ⟨m,bound⟩ : ∃ m, exit y ∨ ∃ i < m, A y i := by
      rcases entry with h | ⟨k,h⟩
      · exact ⟨0,.inl h⟩
      · exact ⟨_,.inr ⟨k,Nat.lt_succ_self k,h⟩⟩
    refine ⟨fun z k => A z k ∨ B z k,?_,max m n,?_⟩
    · rintro z k (ha | hb)
      · obtain ⟨ok,next⟩ := left z k ha
        refine ⟨ok,fun u st => ?_⟩
        obtain ⟨v,e,r⟩ := next u st
        exact ⟨v,e,r.imp_right fun ⟨i,l,h⟩ => ⟨i,l,.inl h⟩⟩
      · obtain ⟨ok,next⟩ := right z k hb
        refine ⟨ok,fun u st => ?_⟩
        obtain ⟨v,e,r⟩ := next u st
        exact ⟨v,e,r.imp_right fun ⟨i,l,h⟩ => ⟨i,l,.inr h⟩⟩
    · intro u mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨_,edge,bound.imp_right fun ⟨i,l,a⟩ => ⟨i,by omega,.inl a⟩⟩
      · obtain ⟨v,e,r⟩ := others u h
        exact ⟨v,e,r.imp_right fun ⟨i,l,b⟩ => ⟨i,by omega,.inr b⟩⟩

theorem Region.fork (ok : x.ok c = true)
    (arms : ∀ t ∈ outgoing p x.state, ∃ y, x.next c t = some y ∧ Region c p y exit) :
    Region c p x exit := by
  obtain ⟨A,body,n,enter⟩ := merge arms
  refine ⟨fun z k => (z = x ∧ k = n) ∨ A z k,.inr ⟨n,.inl ⟨rfl,rfl⟩⟩,?_⟩
  rintro z k (⟨rfl,rfl⟩ | h)
  · refine ⟨ok,fun t st => ?_⟩
    obtain ⟨y,e,r⟩ := enter t (mem_outgoing.mpr st)
    exact ⟨y,e,r.imp_right fun ⟨i,l,a⟩ => ⟨i,l,.inr a⟩⟩
  · obtain ⟨site,next⟩ := body z k h
    refine ⟨site,fun t st => ?_⟩
    obtain ⟨y,e,r⟩ := next t st
    exact ⟨y,e,r.imp_right fun ⟨i,l,a⟩ => ⟨i,l,.inr a⟩⟩

end Theseus.CoreLife

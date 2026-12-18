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

/-- Generate one local obligation per permitted instruction successor.
Use its actual arity, including the alternatives of scalar regions. -/
def outgoing (p : Program) (s : State) := (successors p (choiceArity p s) s).1

theorem mem_outgoing : t ∈ outgoing p s ↔ Step p .all s t := by
  refine ⟨successors_sound _ _ _ _,successors_complete _ _ _ _ ?_⟩
  simp [successors, Nat.le_max_right]

/-- Positive labels for point sets. A label can name a single point
or a symbolic family of points at one program rank. There is no
proposition, transition relation, path or postcondition in this data. -/
inductive Assertion where
  | empty
  | label (n : Nat) (points : Nat → Point)
  | either (left right : Assertion)
  | shift (offset : Nat) (body : Assertion)

def Assertion.Holds : Assertion → Point → Nat → Prop
  | .empty, _, _ => False
  | .label k f, x, n => (∃ j, x = f j) ∧ n = k
  | .either A B, x, n => A.Holds x n ∨ B.Holds x n
  | .shift m A, x, n => ∃ i, A.Holds x i ∧ n = m + i

/-- Verification conditions inspect just one instruction at a time.
Only soundness and termination below need to relate this list to Step. -/
def Local (c : Checks) (p : Program) (exit : Point → Prop) (A : Assertion) : Prop :=
  ∀ x n, A.Holds x n → x.ok c = true ∧
    ∀ t ∈ outgoing p x.state, ∃ y, x.next c t = some y ∧
      (exit y ∨ ∃ k < n, A.Holds y k)

/-- An open interface supports composition. Closed checks fix it to False. -/
def Region (c : Checks) (p : Program) (x : Point) (exit : Point → Prop) : Prop :=
  ∃ A : Assertion, (exit x ∨ ∃ n, A.Holds x n) ∧ Local c p exit A

abbrev To (c : Checks) (p : Program) (x y : Point) := Region c p x (· = y)
abbrev Closed (c : Checks) (p : Program) (x : Point) := Region c p x (fun _ => False)

variable {exit : Point → Prop}

theorem Region.cut (h : exit x) : Region c p x exit :=
  ⟨.empty,.inl h,fun _ _ f => f.elim⟩

theorem To.thenRegion (a : To c p x y) (b : Region c p y exit) :
    Region c p x exit := by
  obtain ⟨A,entry,left⟩ := a
  obtain ⟨B,inB,right⟩ := b
  obtain ⟨m,hy⟩ : ∃ m, exit y ∨ ∃ k < m, B.Holds y k := by
    rcases inB with h | ⟨m,h⟩
    · exact ⟨0,.inl h⟩
    · exact ⟨m+1,.inr ⟨m,Nat.lt_succ_self m,h⟩⟩
  let I : Assertion := .either B (.shift m A)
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

def rule (c : Checks) (p : Program) (x : Point) (accept : Point → Bool) : Bool :=
  x.ok c && (outgoing p x.state).all fun t => (x.next c t).any accept

theorem rule_iff {accept : Point → Bool} : rule c p x accept = true ↔
    x.ok c = true ∧ ∀ t, Step p .all x.state t →
       ∃ y, x.next c t = some y ∧ accept y = true := by
  simp [rule,List.all_eq_true,mem_outgoing,Option.any_eq_true]

theorem Region.stop (ok : x.ok c = true) (fin : x.state = .final o) :
    Region c p x exit := by
  refine ⟨.label 0 (fun _ => x),.inr ⟨0,⟨0,rfl⟩,rfl⟩,?_⟩
  rintro _ n ⟨⟨_,rfl⟩,rfl⟩
  exact ⟨ok,fun t st => by have h := mem_outgoing.mp st; rw [fin] at h; cases h⟩

theorem To.instruction (ok : x.ok c = true) (only : outgoing p x.state = [y.state])
    (next : x.next c y.state = some y) : To c p x y := by
  refine ⟨.label 0 (fun _ => x),.inr ⟨0,⟨0,rfl⟩,rfl⟩,?_⟩
  rintro _ n ⟨⟨_,rfl⟩,rfl⟩
  refine ⟨ok,fun t st => ?_⟩
  rw [only] at st
  obtain rfl := List.mem_singleton.mp st
  exact ⟨_,next,.inl rfl⟩

/-- Pointwise assertion preservation forgets rank. It is independent
of the argument for accessibility below. -/
def Stable (c : Checks) (p : Program) (I : Point → Prop) : Prop :=
  ∀ x, I x → x.ok c = true ∧
    ∀ t, Step p .all x.state t → ∃ y, x.next c t = some y ∧ I y

theorem Closed.stable (h : Closed c p x) :
    ∃ I, I x ∧ Stable c p I := by
  obtain ⟨A,entry,edges⟩ := h
  refine ⟨fun y => ∃ k, A.Holds y k,entry.resolve_left id,?_⟩
  rintro y ⟨k,hy⟩
  obtain ⟨ok,next⟩ := edges y k hy
  refine ⟨ok,fun t st => ?_⟩
  obtain ⟨z,edge,hz⟩ := next _ (mem_outgoing.mpr st)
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
    obtain ⟨y,edge,rest⟩ := (edges x n hx).2 t (mem_outgoing.mpr st)
    obtain ⟨k,lt,hy⟩ := rest.resolve_left id
    rw [← (next_iff.mp edge).2.2]
    exact ih k lt hy

/-- Combine a finite family of charts by disjunction. A branch need
not return to the same point or even return normally. -/
private theorem merge {xs : List State}
    (hs : ∀ t ∈ xs, ∃ y, x.next c t = some y ∧ Region c p y exit) :
    ∃ A : Assertion, Local c p exit A ∧ ∃ n, ∀ t ∈ xs, ∃ y,
      x.next c t = some y ∧ (exit y ∨ ∃ i < n, A.Holds y i) := by
  induction xs with
  | nil => exact ⟨.empty,fun _ _ h => h.elim,0,by simp⟩
  | cons t ts ih =>
    obtain ⟨y,edge,A,entry,left⟩ := hs t List.mem_cons_self
    obtain ⟨B,right,n,others⟩ := ih (fun u mem => hs u (.tail _ mem))
    obtain ⟨m,bound⟩ : ∃ m, exit y ∨ ∃ i < m, A.Holds y i := by
      rcases entry with h | ⟨k,h⟩
      · exact ⟨0,.inl h⟩
      · exact ⟨_,.inr ⟨k,Nat.lt_succ_self k,h⟩⟩
    refine ⟨.either A B,?_,max m n,?_⟩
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
  refine ⟨.either (.label n fun _ => x) A,.inr ⟨n,.inl ⟨⟨0,rfl⟩,rfl⟩⟩,?_⟩
  rintro z k (⟨⟨_,rfl⟩,rfl⟩ | h)
  · refine ⟨ok,fun t st => ?_⟩
    obtain ⟨y,e,r⟩ := enter t st
    exact ⟨y,e,r.imp_right fun ⟨i,l,a⟩ => ⟨i,l,.inr a⟩⟩
  · obtain ⟨site,next⟩ := body z k h
    refine ⟨site,fun t st => ?_⟩
    obtain ⟨y,e,r⟩ := next t st
    exact ⟨y,e,r.imp_right fun ⟨i,l,a⟩ => ⟨i,l,.inr a⟩⟩

end Theseus.CoreLife

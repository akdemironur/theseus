import Theseus.Applications.Seek.Session

/-! An implementation supplies two local iterators, their update,
access and cleanup. The shared proof runs the actual imported loop
and returns the first absolute index with the exact storage cost. -/
namespace Theseus.Applications.Seek
open Library Library.Search Framework
open Logic Logic.Indexed

variable [labels : Labels]
variable {d : Template}

structure Operations (p : Program) (w : Window d) (n : Names) (mode : Mode) (m : Memory)
    (F : Nat → Memory) : Prop where
  size : ∀ i, (F i).blocks.size = m.blocks.size + mode.width
  prior : ∀ i j, j < m.blocks.size → (F i).blocks[j]? = m.blocks[j]?
  runtime : ∀ i, (F i).constantFloor = none
  bound : ∀ i, Bound w n (F i)
  read : ∀ i count, Eval p (resultPtr d n mode) (Method.padded (F i) count)
    (.ptr (w.owner.addr i)) (Method.padded (F i) count)
  more : ∀ i count, i ≤ w.last → (Method.padded (F i) count).blocks.size + mode.extra 2 ≤ 2^31 →
    OrdinaryEval p (Marked.more d n mode) (Method.padded (F i) count)
      (boolean (i != w.last)) (Method.padded (Method.padded (F i) count) (mode.extra 2))
  current : ∀ i count, i < w.last → (Method.padded (F i) count).blocks.size + mode.extra 1 ≤ 2^31 →
    OrdinaryEval p (Marked.current d n mode) (Method.padded (F i) count)
      (.loc (w.owner.addr i)) (Method.padded (Method.padded (F i) count) (mode.extra 1))
  increment : ∀ i count, i < w.last → (Method.padded (F i) count).blocks.size + mode.extra 1 ≤ 2^31 →
    ∃ v, OrdinaryEval p (Marked.step d n mode) (Method.padded (F i) count).enter v
      (Method.padded (F (i+1)) (count + mode.extra 1)).enter
  start : ∀ k vs, To p (.live (entry d n mode k) vs (params w n m).enter)
    (.live (testCode d n mode ++ tail d n mode k) vs (F w.first))
  leave : ∀ i count k vs, To p (.live (.leave :: k) vs (Method.padded (F i) count))
    (.live k vs (Method.padded (params w n m) (mode.width + count)))

namespace Operations
variable {w : Window d} {p : Program} {m : Memory} {n : Names} {mode : Mode}
  {F : Nat → Memory} {i count : Nat} {xs : List Int} {k : Code} {vs : Stack}

abbrev Position := Nat × List Int

def answer (key : Int) (a : Position) : Position :=
  (a.1 + seek key a.2,a.2.drop (seek key a.2))

def live (w : Window d) (m : Memory) (F : Nat → Memory) (a : Position) (mid : Memory) :=
  Suffix w m a.1 a.2 ∧ ∃ paid, mid = Method.padded (F a.1) paid

def inv (w : Window d) (m : Memory) (F : Nat → Memory) (mode : Mode) (a : Position)
    (mid : Memory) :=
  live w m F a mid ∧ mid.blocks.size + mode.extra (4*a.2.length+3) ≤ 2^31

/-- Different stopping reasons give different exact guard costs. -/
inductive Tested (mode : Mode) (key : Int) : Position → Memory → Bool → Memory → Prop where
  | empty (i : Nat) (m : Memory) : Tested mode key (i,[]) m false (Method.padded m (mode.extra 2))
  | found (i : Nat) (m : Memory) (xs : List Int) : Tested mode key (i,key::xs) m false (Method.padded m (mode.extra 3))
  | advance (i : Nat) (m : Memory) (x : Int) (xs : List Int) (ne : x ≠ key) :
      Tested mode key (i,x::xs) m true (Method.padded m (mode.extra 3))

theorem inputs (ops : Operations p w n mode m F) (atStart : Suffix w m i xs) :
    Suffix w (Method.padded (F i) count) i xs :=
  padSuffix (atStart.transport (ops.prior i) (ops.runtime i))

theorem inspect (ops : Operations p w n mode m F) (a : Position) (cur : Memory)
    (ready : inv w m F mode a cur) :
    ∃ b v, Tested mode w.key a cur b v ∧
      OrdinaryEval p (Marked.test d n mode) cur (boolean b) v := by
  obtain ⟨i,xs⟩ := a
  obtain ⟨⟨suffix,c,rfl⟩,space⟩ := ready
  change Suffix w m i xs at suffix
  change (Method.padded (F i) c).blocks.size + mode.extra (4*xs.length+3) ≤ 2^31 at space
  have len := suffix.length
  have enough : (Method.padded (F i) c).blocks.size + mode.extra 2 ≤ 2^31 := by
    cases mode <;> simp only [Mode.extra] at * <;> omega
  have check := ops.more i c (by omega) enough
  cases xs with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    rw [show (i != w.last) = false by simp [len]] at check
    exact ⟨_,_,.empty _ _,Guard.andSkip check⟩
  | cons x xs =>
    rw [bne_iff_ne.mpr (Nat.ne_of_lt suffix.more)] at check
    have credit : mode.extra 3 = mode.extra 2 + mode.extra 1 := by cases mode <;> rfl
    have cmp := mismatch (ops.inputs (count := c + mode.extra 2) suffix) (ops.bound i).pad
      (ops.current i _ suffix.more (by
        rw [Method.padded_size] at space ⊢
        cases mode <;> simp only [Mode.extra] at * <;> omega))
    rw [← Method.padded_add] at cmp
    have path := Guard.andThen (i:=(Marked.test d n mode).info) check cmp
    rw [Method.padded_add,←credit] at path
    by_cases hit : x = w.key
    · subst x
      rw [bne_self_eq_false] at path
      exact ⟨_,_,.found _ _ _,path⟩
    rw [bne_iff_ne.mpr hit] at path
    exact ⟨_,_,.advance _ _ _ _ hit,path⟩

theorem next (ops : Operations p w n mode m F) (a : Position) (u v : Memory)
    (ready : inv w m F mode a u) (tested : Tested mode w.key a u true v) :
    ∃ b out, CheckedExec p (Marked.loopBody d n mode) v out ∧ inv w m F mode b out ∧
      b.2.length < a.2.length ∧ answer w.key b = answer w.key a ∧
      out.blocks.size + mode.extra (tests w.key b.2) = u.blocks.size + mode.extra (tests w.key a.2) := by
  cases tested with
  | advance i m' x xs miss =>
    obtain ⟨⟨suffix,c,rfl⟩,space⟩ := ready
    change Suffix w m i (x::xs) at suffix
    simp only [List.length_cons,Method.padded_size,ops.size] at space
    rw [Method.padded_add]
    obtain ⟨_,step⟩ := ops.increment i (c+mode.extra 3) suffix.more (by
      rw [Method.padded_size,ops.size]
      cases mode <;> simp only [Mode.extra] at * <;> omega)
    refine ⟨(i+1,xs),_,Guard.inBlock step,⟨⟨suffix.advance,_,rfl⟩,?_⟩,by simp,?_,?_⟩
    · simp only [Method.padded_size,ops.size]
      cases mode <;> simp only [Mode.extra] at * <;> omega
    · simp only [answer,seek,miss,↓reduceIte,List.drop_succ_cons,Prod.mk.injEq,and_true]
      omega
    · simp only [Method.padded_size,ops.size,tests,miss,↓reduceIte]
      cases mode <;> simp only [Mode.extra] <;> omega

omit labels in
theorem stop (a : Position) (u v : Memory) (ready : inv w m F mode a u)
    (tested : Tested mode w.key a u false v) :
    live w m F (answer w.key a) v ∧
      v.blocks.size = u.blocks.size + mode.extra (tests w.key a.2) := by
  cases tested <;>
    obtain ⟨⟨suffix,c,rfl⟩,_⟩ := ready <;>
    simp only [live,answer,seek,tests,↓reduceIte,List.drop_zero,Nat.add_zero,Method.padded_size,
      Method.padded_add] <;> exact ⟨⟨suffix,_,rfl⟩,by omega⟩

theorem traverse (ops : Operations p w n mode m F) (data : Suffix w m w.first xs)
    (space : m.blocks.size + mode.room xs.length ≤ 2^31) (phase : Object.Ordinary k) :
    To p (.live (entry d n mode k) vs (params w n m).enter)
      (.live k (.num (w.first + seek w.key xs : Nat) :: vs)
        (Method.padded m (mode.slots w.key xs))) := by
  have initial : inv w m F mode (w.first,xs) (F w.first) := by
    refine ⟨⟨data,0,rfl⟩,?_⟩
    rw [ops.size,Nat.add_assoc]
    exact space
  obtain ⟨out,⟨suffix,count,rfl⟩,cost,path⟩ :=
    While.account (k:=tail d n mode k) (vs:=vs)
      (inv w m F mode) (fun a => a.2.length) (fun a => mode.extra (tests w.key a.2))
      (answer w.key) (Tested mode w.key) (live w m F) phase initial ops.inspect ops.next stop
  rw [Method.padded_size,ops.size,ops.size] at cost
  have slots : count = mode.extra (tests w.key xs) := Nat.add_left_cancel cost
  subst count
  refine (ops.start k vs).trans (path.trans ?_)
  refine (return_value (ops.bound _).pad (ops.inputs suffix) (ops.read _ _)).trans ?_
  exact (ops.leave _ _ _ _).trans finish_call

end Operations
end Theseus.Applications.Seek

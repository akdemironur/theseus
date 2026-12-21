import Theseus.Framework.ProtocolCounters

/-! Replay the public wrapper events, starting with the exact scripts
    and configured output cells. A key is a worker and its local sequence
    number. The log itself remains part of every continuation boundary. -/
namespace Theseus.Framework.Protocol
open Library.Concurrent

inductive Entry (O A : Type) where
  | called (op : O) (old : Int)
  | saved (op : O) (old : Int) (answer : A) (value : Int) (returned : Bool)
  deriving DecidableEq, Repr

abbrev Index (O A : Type) := Bool → Nat → Option (Entry O A)

structure Boundary (O A X : Type) where
  workers : Workers O A
  log : Log O A
  current : X
  index : Index O A

variable {O A X : Type} {c : Source O A} {d : Model O A X}
  {ws : Workers O A} {op : O} {os : List O} {a : A} {z : Int}
  {t : Bool} {x : X} {h : Log O A} {s u : Boundary O A X}

def start (c : Source O A) (d : Model O A X) : Boundary O A X :=
  ⟨c.workers,[],d.start,fun _ _ => none⟩

def put (f : Index O A) (t : Bool) (j : Nat) (entry : Option (Entry O A)) : Index O A :=
  fun w i => if t = w ∧ i = j then entry else f w i

def Entry.close : Entry O A → Entry O A
  | .saved o old answer value _ => .saved o old answer value true
  | other => other

/-- A total fold on emitted events. Only extensions checked against the
    launch constructors below carry a claim about execution. -/
def advance (d : Model O A X) (s : Boundary O A X) (e : Event O A) : Boundary O A X :=
  match e with
  | .call t j old op =>
    ⟨update s.workers t ((s.workers t).invoke op),s.log ++ [e],s.current,
      put s.index t j (some (.called op old))⟩
  | .commit t j answer =>
    match (s.workers t).pc with
    | .wait op =>
      let old := (s.workers t).last
      let result := d.apply t op old s.current
      ⟨update s.workers t ((s.workers t).save answer result.1.2),s.log ++ [e],result.2,
        put s.index t j (some (.saved op old answer result.1.2 false))⟩
    | _ => s
  | .ret t j _ =>
    ⟨update s.workers t (s.workers t).resume,s.log ++ [e],s.current,
      put s.index t j ((s.index t j).map Entry.close)⟩

def replay (c : Source O A) (d : Model O A X) (h : Log O A) :=
  h.foldl (advance d) (start c d)

/-- No free choice of operation, old cell, sequence or answer. -/
inductive Allows (d : Model O A X) (s : Boundary O A X) : Event O A → Prop
  | call {t : Bool} {op : O} {os : List O} (idle : (s.workers t).pc = .idle) (todo : (s.workers t).todo = op :: os) :
      Allows d s (.call t (s.workers t).seq (s.workers t).last op)
  | commit {t : Bool} {op : O} {a : A} {z : Int} {y : X} (waiting : (s.workers t).pc = .wait op)
      (effect : d.apply t op (s.workers t).last s.current = ((a,z),y)) :
      Allows d s (.commit t (s.workers t).seq a)
  | ret {t : Bool} {a : A} (ready : (s.workers t).pc = .reply a) :
      Allows d s (.ret t (s.workers t).seq a)

inductive Extension (d : Model O A X) (s : Boundary O A X) :
    Log O A → Boundary O A X → Prop
  | empty : Extension d s [] s
  | snoc {h : Log O A} {u : Boundary O A X} {e : Event O A} : Extension d s h u → Allows d u e → Extension d s (h ++ [e]) (advance d u e)

theorem Extension.exact (ok : Extension d s h u) :
    h.foldl (advance d) s = u ∧ u.log = s.log ++ h := by
  induction ok with
  | empty => exact ⟨rfl,(List.append_nil _).symm⟩
  | snoc _ next ih =>
    refine ⟨by rw [List.foldl_append,ih.1];rfl,?_⟩
    cases next with
    | call | ret => simp only [advance,ih.2,List.append_assoc]
    | commit waiting => simp only [advance,waiting,ih.2,List.append_assoc]

theorem Extension.append {v : Boundary O A X} {tail : Log O A}
    (head : Extension d s h u) (more : Extension d u tail v) :
    Extension d s (h ++ tail) v := by
  induction more with
  | empty => simpa only [List.append_nil] using head
  | snoc _ next ih => rw [← List.append_assoc];exact .snoc ih next

theorem Extension.sound (ok : Extension d s h u)
    (before : Trace c d s.workers s.log s.current) : Trace c d u.workers u.log u.current := by
  induction ok with
  | empty => exact before
  | snoc _ next ih =>
    cases next with
    | call idle todo => exact ih.call idle todo
    | ret ready => exact ih.ret ready
    | commit waiting effect =>
      simp only [advance,waiting,effect]
      exact ih.commit waiting effect

theorem derive (trace : Trace c d ws h x) :
    ∃ index, Extension d (start c d) h ⟨ws,h,x,index⟩ := by
  induction trace with
  | empty => exact ⟨_,.empty⟩
  | @call ws h x t op os _ idle todo ih =>
    obtain ⟨index,run⟩ := ih
    exact ⟨_,.snoc run (.call idle todo)⟩
  | @ret ws h x t a _ ready ih =>
    obtain ⟨index,run⟩ := ih
    exact ⟨_,.snoc run (.ret ready)⟩
  | @commit ws h x t op a z y _ waiting effect ih =>
    obtain ⟨index,run⟩ := ih
    have step := run.snoc (.commit (t:=t) (op:=op) (a:=a) (z:=z) (y:=y) waiting effect)
    simp only [advance,waiting,effect] at step
    exact ⟨_,step⟩


theorem Extension.split {head tail : Log O A} (run : Extension d s h u)
    (eq : h = head ++ tail) :
    ∃ mid, Extension d s head mid ∧ Extension d mid tail u := by
  induction run generalizing head tail with
  | empty =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨_,.empty,.empty⟩
  | @snoc h u e before next ih =>
    have rev := List.reverse_reverse tail
    cases val : tail.reverse with
    | nil =>
      rw [val,List.reverse_nil] at rev
      subst tail
      rw [List.append_nil] at eq
      subst head
      exact ⟨_,.snoc before next,.empty⟩
    | cons a back =>
      rw [val,List.reverse_cons] at rev
      subst tail
      rw [← List.append_assoc] at eq
      obtain ⟨same,last⟩ := List.append_inj eq (by
        have := congrArg List.length eq
        simp only [List.length_append,List.length_singleton] at this ⊢
        omega)
      cases last
      obtain ⟨mid,prefixRun,suffix⟩ := ih same
      exact ⟨mid,prefixRun,.snoc suffix next⟩

structure Agreement (c : Source O A) (d : Model O A X) (ws : Workers O A)
    (h : Log O A) (x : X) : Prop where
  run : Extension d (start c d) h (replay c d h)
  workers : (replay c d h).workers = ws
  log : (replay c d h).log = h
  model : (replay c d h).current = x

theorem agree (trace : Trace c d ws h x) : Agreement c d ws h x := by
  obtain ⟨index,run⟩ := derive trace
  have eq : replay c d h = ⟨ws,h,x,index⟩ := run.exact.1
  constructor <;> rw [eq]
  · exact run
  all_goals rfl

theorem trace_iff : Trace c d ws h x ↔ Agreement c d ws h x := by
  refine ⟨agree,fun proof => ?_⟩
  have ok := proof.run.sound (c:=c) .empty
  rw [proof.workers,proof.log,proof.model] at ok
  exact ok

theorem extend {tail : Log O A} (trace : Trace c d ws h x)
    (more : Extension d (replay c d h) tail u) :
    replay c d (h ++ tail) = u ∧ Trace c d u.workers (h ++ tail) u.current := by
  have all := (agree trace).run.append more
  have run := all.sound (c:=c) .empty
  rw [all.exact.2] at run
  exact ⟨all.exact.1,run⟩

end Theseus.Framework.Protocol

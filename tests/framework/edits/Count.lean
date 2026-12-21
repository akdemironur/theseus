import A
import Theseus.Framework.Occurrence
import Theseus.Framework.SelectionMode
import Theseus.Logic.IndexedRules
import Theseus.Logic.IteratorRules
import Theseus.Logic.ManyRules
import Theseus.Logic.PreInc
import Theseus.Logic.ReturnRules

/-! Local rules for the materialized int-pointer hit_count. The comparison,
    branch arms and cursor update are independent proof obligations. Paths
    resolve against the selected native body, including the loop's scope.
    The rules quantify over the surrounding program because these
    expressions do not call functions or read other declarations. -/
namespace Count
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Logic.Iter

def selected := cpp_select% (select Pair.a_declarations (.free "hit_count")
  (some "int (const int *&, const int *const &, int)"))

def node (path : List Nat) := (Occurrence.Node.stmt selected.fn.body).atPath path

def expr (path : List Nat) : Option Expr :=
  match node path with
  | some (.expr e) => some e
  | _ => none

def stmt (path : List Nat) : Option Stmt :=
  match node path with
  | some (.stmt s) => some s
  | _ => none

def localDecl : Option Param :=
  match stmt [0,0] with
  | some (.decl p _) => some p
  | _ => none

def it := (selected.fn.params[0]?).get (by rfl)
def stop := (selected.fn.params[1]?).get (by rfl)
def key := (selected.fn.params[2]?).get (by rfl)
def hits := localDecl.get (by rfl)
def guardExpr := (expr [1,0]).get (by rfl)
def body := (stmt [1,1]).get (by rfl)
def compareExpr := (expr [1,1,0,0]).get (by rfl)
def readExpr := (expr [1,1,0,0,0]).get (by rfl)
def hit := (stmt [1,1,0,1]).get (by rfl)
def miss := (stmt [1,1,0,2]).get (by rfl)
def bump := (expr [1,1,0,1,0,0]).get (by rfl)
def stepExpr := (expr [1,1,1,0]).get (by rfl)
def result := (expr [2,0]).get (by rfl)

def decision : Occurrence.At Pair.a ⟨``Pair.a,[1,1,0,0]⟩ selected.key selected.signature 9
    (.expr compareExpr) := ⟨selected,rfl,rfl,rfl,rfl⟩

theorem shape :
    selected.fn.params = [⟨it.id,.ptr .int,true⟩,⟨stop.id,.ptr .int,true⟩,⟨key.id,.int,false⟩] ∧
    selected.fn.result = .int ∧ hits.ty = .int ∧ hits.isRef = false ∧
    [it.id,stop.id,key.id,hits.id].Nodup ∧
    node [1] = some (.stmt (.loop guardExpr body .skip true)) ∧
    body = .block [.branch compareExpr hit miss,.eval stepExpr] ∧
    hit = .block [.eval bump] ∧ miss = .skip :=
  ⟨rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl⟩

structure Site where
  array : Owner
  first : Nat
  limit : Nat
  cursor : Addr
  sentinel : Addr
  needle : Addr
  count : Addr
  intArray : array.ty = .int
  separate : [array.block,cursor.block,sentinel.block,needle.block,count.block].Nodup

def Site.pos (s : Site) (i : Nat) : Position := ⟨s.array,i⟩

/-- The count bounds correspond to the processed prefix. A subrange may
    start strictly after the beginning of the allocation. -/
structure Bounds (s : Site) (i : Nat) (n : Int) : Prop where
  first : s.first ≤ i
  last : i ≤ s.limit
  length : s.limit - s.first ≤ 2147483647
  lower : 0 ≤ n
  upper : n ≤ (i : Int) - s.first

variable {s : Site} {m : Memory} {n x y : Int} {i : Nat} {p : Program}

theorem Bounds.safe (h : Bounds s i n) (more : i < s.limit) : Fits (n+1) := by
  obtain ⟨_,_,_,_,_⟩ := h
  unfold Fits
  omega

theorem Bounds.found (h : Bounds s i n) (more : i < s.limit) : Bounds s (i+1) (n+1) := by
  obtain ⟨_,_,_,_,_⟩ := h
  constructor <;> omega

theorem Bounds.skipped (h : Bounds s i n) (more : i < s.limit) : Bounds s (i+1) n := by
  obtain ⟨_,_,_,_,_⟩ := h
  constructor <;> omega

structure Cursor (s : Site) (m : Memory) (i : Nat) (c : Block) : Prop where
  span : Span m (s.pos i) (s.pos s.limit)
  lookup : m.lookup it.id = .ok (.loc s.cursor)
  current : Slot m s.cursor c c.generation (.ptr .int) .live (.ptr (s.array.addr i))
  endName : m.lookup stop.id = .ok (.loc s.sentinel)
  endSlot : ∃ b, Slot m s.sentinel b b.generation (.ptr .int) .live (.ptr (s.array.addr s.limit))

structure Counter (s : Site) (m : Memory) (n : Int) (b : Block) : Prop where
  lookup : m.lookup hits.id = .ok (.loc s.count)
  value : Slot m s.count b b.generation .int .live (.num n)

structure Readable (s : Site) (m : Memory) (i : Nat) (x y : Int) : Prop where
  element : ∃ b, Slot m (s.array.addr i) b s.array.generation .int .live (.num x)
  keyName : m.lookup key.id = .ok (.loc s.needle)
  keySlot : ∃ b, Slot m s.needle b b.generation .int .live (.num y)

variable {c b : Block}

theorem Cursor.test (h : Cursor s m i c) :
    Eval p guardExpr m (boolean (i != s.limit)) m := by
  obtain ⟨_,last⟩ := h.endSlot
  exact h.span.firstValid.live.ne h.span.firstValid.bound h.span.lastValid.bound rfl
    (fun _ _ => rfl) (eval_read (Eval.var h.lookup) h.current (by simp))
      (eval_read (Eval.var h.endName) last (by simp))

theorem Cursor.read (h : Cursor s m i c) (more : i < s.limit)
    (input : Readable s m i x y) : Eval p readExpr m (.num x) m := by
  obtain ⟨_,slot⟩ := input.element
  exact eval_read (h.span.dereference more
    (eval_read (Eval.var h.lookup) h.current (by simp))) slot (by simp)

theorem Readable.compare (input : Readable s m i x y) (read : Eval p readExpr m (.num x) m) :
    Eval p compareExpr m (boolean (x == y)) m := by
  obtain ⟨_,slot⟩ := input.keySlot
  exact Eval.binary read (eval_read (Eval.var input.keyName) slot (by simp)) rfl rfl rfl rfl

def moved (m : Memory) (s : Site) (i : Nat) (c : Block) :=
  put m s.cursor c (.ptr (s.array.addr (i+1)))

def increased (m : Memory) (s : Site) (n : Int) (b : Block) :=
  put m s.count b (.num (n+1))

theorem Cursor.advance (h : Cursor s m i c) (more : i < s.limit) :
    Eval p stepExpr m (.loc s.cursor) (moved m s i c) := by
  have slot : Slot m s.cursor c c.generation (.ptr s.array.ty) .live (.ptr (s.array.addr i)) := by
    rw [s.intArray]
    exact h.current
  exact (h.span.increment more (Eval.var h.lookup) slot).1

theorem Counter.increment (h : Counter s m n b) (safe : Fits (n+1)) :
    Eval p bump m (.loc s.count) (increased m s n b) :=
  Eval.preinc (Eval.var h.lookup) rfl h.value.modifiable (h.value.load (by simp)) safe (h.value.write _)

/-- The edited operation is assembled from the native operands of its
    own selection. The two occurrences of the counter are separately
    checked. The parent must justify the result type, literal value and
    both evaluation orders at the selected addition. -/
theorem Counter.target {atVar : Info} (h : Counter s m n b) :
    Eval p (.var atVar hits.id) m (.loc s.count) m := Eval.var h.lookup

theorem Counter.read {atVar atRead : Info} (h : Counter s m n b) :
    Eval p (.cast atRead "LValueToRValue" (.var atVar hits.id)) m (.num n) m :=
  eval_read h.target h.value (by simp)

theorem Counter.assign {target read one : Expr} {atStore atAdd : Info}
    (h : Counter s m n b) (safe : Fits (n+1))
    (lhs : Eval p target m (.loc s.count) m) (rhs : Eval p read m (.num n) m)
    (unit : Eval p one m (.num 1) m) (signed : atAdd.ty = .int)
    (orders : ∀ k vs, CoreLife.outgoing p (.live (.eval (.binary atAdd "+" read one) :: k) vs m) =
      [.live (.eval read :: .eval one :: .binary atAdd "+" false :: k) vs m,
       .live (.eval one :: .eval read :: .binary atAdd "+" true :: k) vs m]) :
    Eval p (.binary atStore "=" target (.binary atAdd "+" read one)) m (.loc s.count)
      (increased m s n b) :=
  eval_assign (Eval.add signed orders rhs unit safe) lhs h.value

/-- Neither implementation can increment INT_MAX. This is a fact about
    the checked operators, independent of induction or the range bound. -/
theorem Counter.overflow (h : Counter s m 2147483647 b) :
    unaryOp m .int "++" false (.loc s.count) = .error (.ub "signed integer overflow") ∧
    binaryOp m .int "+" (.num 2147483647) (.num 1) = .error (.ub "signed integer overflow") := by
  constructor
  · simp only [unaryOp,h.value.modifiable,h.value.load (by simp),Bind.bind,Except.bind]
    rfl
  · rfl

theorem Counter.returned (h : Counter s m n b) : Eval p result m (.num n) m :=
  eval_read (Eval.var h.lookup) h.value (by simp)

/-- Empty block entry preserves lookups, but each operation still needs
    its own liveness and alias facts. -/
theorem Cursor.enter (h : Cursor s m i c) : Cursor s m.enter i c := by
  obtain ⟨e,slot⟩ := h.endSlot
  have live : Live m.enter s.array := h.span.firstValid.live.transport rfl h.current.runtime
  exact ⟨live.span h.span.ordered h.span.lastValid.bound,h.lookup,
    h.current.transport rfl h.current.runtime,h.endName,e,slot.transport rfl slot.runtime⟩

theorem Readable.enter (h : Readable s m i x y) : Readable s m.enter i x y := by
  obtain ⟨d,element⟩ := h.element
  obtain ⟨k,keySlot⟩ := h.keySlot
  exact ⟨⟨d,element.transport rfl element.runtime⟩,h.keyName,k,keySlot.transport rfl keySlot.runtime⟩

theorem Counter.enter (h : Counter s m n b) : Counter s m.enter n b :=
  ⟨h.lookup,h.value.transport rfl h.value.runtime⟩

def saved (b : Block) (a : Addr) (v : Value) : Block :=
  {b with cells := b.cells.insert a.index v}

theorem Counter.updated (h : Counter s m n b) :
    Counter s (increased m s n b) (n+1) (saved b s.count (.num (n+1))) :=
  ⟨h.lookup,h.value.after trivial⟩

theorem Counter.afterMove (h : Counter s m n b) (c : Block) (i : Nat) :
    Counter s (moved m s i c) n b := by
  have ne : s.cursor.block ≠ s.count.block := by
    have sep := s.separate
    simp at sep
    exact sep.2.1.2.2
  exact ⟨h.lookup,h.value.transport (by simp [moved,put,ne]) h.value.runtime⟩

theorem Cursor.afterCount (h : Cursor s m i c) (count : Counter s m n b) :
    Cursor s (increased m s n b) i c := by
  have sep := s.separate
  simp at sep
  have ne₁ : s.count.block ≠ s.cursor.block := Ne.symm sep.2.1.2.2
  have ne₂ : s.count.block ≠ s.sentinel.block := Ne.symm sep.2.2.1.2
  obtain ⟨e,slot⟩ := h.endSlot
  have frame : Changes m (increased m s n b) 0 (· = s.count.block) :=
    Changes.write count.value _ rfl
  exact ⟨h.span.preserve frame,h.lookup,h.current.transport
    (by simp [increased,put,ne₁]) h.current.runtime,h.endName,e,
    slot.transport (by simp [increased,put,ne₂]) slot.runtime⟩

theorem Cursor.progress (h : Cursor s m i c) (more : i < s.limit) :
    Cursor s (moved m s i c) (i+1) (saved c s.cursor (.ptr (s.array.addr (i+1)))) := by
  have ne : s.cursor.block ≠ s.sentinel.block := by
    have sep := s.separate
    simp at sep
    exact sep.2.1.1
  obtain ⟨e,slot⟩ := h.endSlot
  have frame : Changes m (moved m s i c) 0 (· = s.cursor.block) :=
    Changes.write h.current _ rfl
  exact ⟨(h.span.advance more).preserve frame,h.lookup,h.current.after trivial,h.endName,e,
    slot.transport (by simp [moved,put,ne]) slot.runtime⟩

theorem Cursor.missFrame (h : Cursor s m i c) :
    Changes m (moved m s i c) 0 (· = s.cursor.block) :=
  Changes.write h.current _ rfl

theorem Counter.hitFrame (h : Counter s m n b) (cursor : Cursor s m i c) :
    Changes m (moved (increased m s n b) s i c) 0
      (fun j => j = s.count.block ∨ j = s.cursor.block) :=
  (Changes.write (W := fun j => j = s.count.block ∨ j = s.cursor.block)
    h.value (.num (n+1)) (.inl rfl)).trans
      ((cursor.afterCount h).missFrame.widen (fun _ eq => .inr eq))

/-- All three composition rules expose their immediate children. The
    changed conditional may require a different first child while the
    independent range and cursor obligations keep their original types. -/
theorem scopeOne {m out : Memory} {e : Expr} {v : Value}
    (eval : Eval p e m.enter v out.enter) : Exec p (.block [.eval e]) m out := by
  intro k vs
  exact Arguments.block.trans (((Exec.discard eval) _ _).trans (Arguments.leave rfl))

theorem choose {m out : Memory} {test : Expr} {yes no : Stmt} {v : Value} {flag : Bool}
    (comparison : Eval p test m v m) (taken : truth v = .ok flag)
    (arm : Exec p (if flag then yes else no) m out) :
    Exec p (.branch test yes no) m out := by
  intro k vs
  refine To.step (u := .live (.eval test :: .choose test.info [.exec yes] [.exec no] :: k)
    vs m) rfl rfl ?_
  refine (comparison _ _).trans ((To.choose taken).trans ?_)
  cases flag <;> exact arm k vs

theorem sequence {m mid out : Memory} {first : Stmt} {e : Expr} {v : Value}
    (branch : Exec p first m.enter mid.enter) (advance : Eval p e mid.enter v out.enter) :
    Exec p (.block [first,.eval e]) m out := by
  intro k vs
  exact Arguments.block.trans ((branch _ _).trans
    (((Exec.discard advance) _ _).trans (Arguments.leave rfl)))

theorem skip : Exec p miss m m := Exec.skip

theorem yes {x y : Int} (eq : x = y) : truth (boolean (x == y)) = .ok true := by
  rw [eq,beq_self_eq_true]
  rfl

theorem no {x y : Int} (ne : x ≠ y) : truth (boolean (x == y)) = .ok false := by
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/- These anonymous compositions are checks of the primitive interface.
   Reusing a completed branch as a named lemma would obscure which work
   inside the parent was reconstructed. -/
example (cursor : Cursor s m i c) (read : Readable s m i x y) (count : Counter s m n b)
    (bounds : Bounds s i n) (more : i < s.limit) (ne : x ≠ y) :
    Exec Pair.a body m (moved m s i c) ∧
    Cursor s (moved m s i c) (i+1) (saved c s.cursor (.ptr (s.array.addr (i+1)))) ∧
    Counter s (moved m s i c) n b ∧ Bounds s (i+1) n ∧
    Changes m (moved m s i c) 0 (· = s.cursor.block) := by
  refine ⟨?_,cursor.progress more,count.afterMove c i,bounds.skipped more,cursor.missFrame⟩
  refine sequence (mid := m) ?_ (cursor.enter.advance more)
  exact choose (read.enter.compare (cursor.enter.read more read.enter)) (no ne) skip

example (cursor : Cursor s m i c) (read : Readable s m i x y) (count : Counter s m n b)
    (bounds : Bounds s i n) (more : i < s.limit) (eq : x = y) :
    let out := moved (increased m s n b) s i c
    Exec Pair.a body m out ∧
    Cursor s out (i+1) (saved c s.cursor (.ptr (s.array.addr (i+1)))) ∧
    Counter s out (n+1) (saved b s.count (.num (n+1))) ∧ Bounds s (i+1) (n+1) ∧
    Changes m out 0 (fun j => j = s.count.block ∨ j = s.cursor.block) := by
  have current := cursor.afterCount count
  refine ⟨?_,current.progress more,count.updated.afterMove c i,bounds.found more,
    count.hitFrame cursor⟩
  refine sequence (mid := increased m s n b) ?_ (current.enter.advance more)
  refine choose (read.enter.compare (cursor.enter.read more read.enter)) (yes eq) ?_
  exact scopeOne (count.enter.enter.increment (bounds.safe more))

theorem Cursor.stopped (h : Cursor s m s.limit c) : Eval p guardExpr m (.num 0) m := by
  have endTest := h.test (p := p)
  rw [show (s.limit != s.limit) = false by simp] at endTest
  exact endTest

namespace Witness
/- One-element input. The key and element are independent, so both
   equality outcomes are inhabited. The cursor advances to one past. -/
def site : Site :=
  ⟨⟨1,0,.int,1⟩,0,1,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩,rfl,by decide⟩

def scalar (t : Ty) (v : Value) : Block :=
  { storage := .auto, ty := some t, size := 1, fill := .uninit,
    cells := (∅ : Std.TreeMap Nat Value).insert 0 v }

def iterator := scalar (.ptr .int) (.ptr (site.array.addr 0))
def sentinel := scalar (.ptr .int) (.ptr (site.array.addr 1))
def zero := scalar .int (.num 0)

def start (x y : Int) : Memory :=
  { blocks := #[none,some (scalar .int (.num x)),some iterator,
      some sentinel,some (scalar .int (.num y)),some zero]
    scopes := [{ names := [(hits.id,site.count),(key.id,site.needle),
        (stop.id,site.sentinel),(it.id,site.cursor)] }] }

theorem range (x y : Int) : Live (start x y) site.array :=
  ⟨by decide,by decide,⟨scalar .int (.num x),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem cursor (x y : Int) : Cursor site (start x y) 0 iterator :=
  ⟨(range x y).span (by decide) (by decide),rfl,
    ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩,rfl,
    sentinel,⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩⟩

theorem input (x y : Int) : Readable site (start x y) 0 x y :=
  ⟨⟨scalar .int (.num x),⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩⟩,
    rfl,scalar .int (.num y),⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩⟩

theorem counter (x y : Int) : Counter site (start x y) 0 zero :=
  ⟨rfl,⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩⟩

theorem initial : Bounds site 0 0 :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem stopGuard (x y : Int) :
    let out := moved (start x y) site 0 iterator
    Eval Pair.a guardExpr out (.num 0) out :=
  ((cursor x y).progress (by decide)).stopped

theorem onePast (x y : Int) :
    (start x y).load (.loc (site.array.addr site.limit)) = .error (.ub "out-of-bounds access") ∧
      ¬ Span (start x y) (site.pos site.limit).next (site.pos site.limit) :=
  ⟨(range x y).end_not_readable,Span.cannot_advance_end⟩

theorem stale (x y : Int) : ¬ Live (start x y) {site.array with generation := 1} :=
  Live.replaced (b := scalar .int (.num x)) rfl (by change 0 ≠ 1; decide)

theorem overflow : ¬ Fits (2147483647 + 1) := by unfold Fits; decide
end Witness

#print axioms shape
#print axioms Bounds.safe
#print axioms Cursor.test
#print axioms Cursor.read
#print axioms Readable.compare
#print axioms Cursor.advance
#print axioms Counter.assign
#print axioms Counter.overflow
#print axioms Counter.increment
#print axioms Counter.returned
#print axioms Cursor.progress
#print axioms Cursor.missFrame
#print axioms Counter.hitFrame
#print axioms Witness.input
#print axioms Witness.counter
#print axioms Witness.stopGuard
#print axioms Witness.onePast
#print axioms Witness.stale
#print axioms Witness.overflow
end Count

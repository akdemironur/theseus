import Theseus.Library.Ring.Dereference

/-! Prefix movement returns the same iterator by reference. Increment
may produce the one-past logical position. Decrement at a positive
position is the operation used by back(). -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

inductive Direction
  | forward
  | backward

namespace Direction

def name : Direction → String
  | .forward =>
    "_ZN6nonstd14ring_span_lite6detail13ring_iteratorINS0_9ring_spanIiNS0_14default_popperIiEELb0EEELb0EEppEv"
  | .backward =>
    "_ZN6nonstd14ring_span_lite6detail13ring_iteratorINS0_9ring_spanIiNS0_14default_popperIiEELb0EEELb0EEmmEv"

def next (j : Nat) : Direction → Nat
  | .forward => j+1
  | .backward => j-1

def allowed (j count : Nat) : Direction → Prop
  | .forward => j < count
  | .backward => 0 < j ∧ j ≤ count

def change : Direction → Stmt
  | .forward => .eval (.unary (Source.info "1003:9" .ulong .lvalue) "++" false
    (Source.iteratorField "1003:11" indexId .ulong))
  | .backward => .eval (.unary (Source.info "1013:9" .ulong .lvalue) "--" false
    (Source.iteratorField "1013:11" indexId .ulong))

def result : Direction → Expr
  | .forward => Source.iteratorSelf "1003:25" "1003:26"
  | .backward => Source.iteratorSelf "1013:25" "1013:26"

theorem definition {p : Program} (d : Direction) (link : Header.Linked library p) :
    p.funcs.find? (·.name == d.name) =
      some (Source.iteratorMethod d.name .none (.record iteratorName)
        [d.change,.ret (some d.result)]) := by
  cases d <;> exact link.function rfl

theorem valid {d : Direction} {j count : Nat} (h : d.allowed j count) : d.next j ≤ count := by
  cases d <;> simp only [allowed,next] at * <;> omega

end Direction

namespace Cursor
variable {p : Program} {m : Memory} {a : Addr} {b c : Block} {it : IteratorSite}
  {d : Direction} {j count : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

def updated (m : Memory) (it : IteratorSite) (c : Block) (n : Nat) :=
  put m it.index c (.num n)

theorem change (h : Cursor it m a j b c) (allow : d.allowed j count) (bound : count ≤ 2^32) :
    Exec p d.change (iteratorBody it .none m)
      (iteratorBody it .none (updated m it c (d.next j))) := by
  unfold updated iteratorBody
  rw [← Method.put_body h.position]
  cases d with
  | forward =>
    have lt : j < count := allow
    exact Exec.discard (Eval.size_inc (n := j)
      (iteratorField h.receiver (arg := .none) trivial h.index "1003:11" .ulong)
      rfl (Method.slot h.position) (by omega))
  | backward =>
    have pos : 0 < j ∧ j ≤ count := allow
    exact Exec.discard (Eval.size_dec (n := j)
      (iteratorField h.receiver (arg := .none) trivial h.index "1013:11" .ulong)
      rfl (Method.slot h.position) pos.1 (by omega))

theorem moved (h : Cursor it m a j b c) (n : Nat) :
    Cursor it (updated m it c n) a n b {c with cells := c.cells.insert it.index.index (.num n)} := by
  obtain ⟨_,target⟩ := h.target
  exact ⟨h.receiver.afterWord h.position _,h.direct,h.index,h.parent,h.position.after trivial,
    _,word_other h.position target (by intro eq; cases eq) _⟩

theorem pad (h : Cursor it m a j b c) (n : Nat) :
    Cursor it (Method.padded m n) a j b c := by
  obtain ⟨_,target⟩ := h.target
  exact ⟨{h.receiver with
    present := (Object.holes_at (Array.getElem?_eq_some_iff.mp h.receiver.present).choose n).trans
      h.receiver.present},h.direct,h.index,h.parent,Method.slot_pad h.position,_,Method.slot_pad target⟩

theorem move (link : Header.Linked library p) (h : Cursor it m a j b c)
    (allow : d.allowed j count) (bound : count ≤ 2^32)
    (hd : gather order stack = ([.ptr it.loc],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i d.name order :: k) stack m)
      (.live k (.loc it.loc :: vs) (Method.padded (updated m it c (d.next j)) 1)) := by
  have ordinary : isVirtual d.name = false := by cases d <;> rfl
  have value : Eval p d.result (iteratorBody it .none (updated m it c (d.next j))) (.loc it.loc)
      (iteratorBody it .none (updated m it c (d.next j))) := by
    have now := (h.moved (d.next j)).receiver
    cases d <;> exact iteratorSelf now (arg := .none) trivial _ _
  refine (iterator_enter (arg := .none) (ty := .record iteratorName)
    (stmts := [d.change,.ret (some d.result)]) h.receiver ordinary (d.definition link)
    trivial hd phase space).trans ?_
  refine (h.change allow bound _ _).trans ((Arguments.ret value).trans ?_)
  exact iterator_leave (arg := .none) (cost := 0) rfl

end Cursor
end Theseus.Library.Ring

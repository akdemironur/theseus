import Theseus.Library.Dynamic.ClientStorage
import Theseus.Library.Queue.ClientArray

/-! Save an element of the reassembled buffer into a new automatic int.
Its declaration reserves the new block before evaluating the subscript. -/

noncomputable section
namespace Theseus.Library.Dynamic.Client
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
open Reverse.Client (eval_atom)
local bi (IProp CppGF)

namespace Layout
def target (d : Layout) (m : Memory) : Site := ⟨d.answerId,m.blocks,d.scope,[{}]⟩

def saved (d : Layout) (m : Memory) (x : Int) :=
  (d.target m).install ((d.target m).liveInt x)
end Layout

def localInt (γ : GName) (j : Nat) (x : Int) :=
  iprop(owner γ j .auto .int 1 ∗ slice γ ⟨j,0⟩ 0 [x])

variable {d : Layout} {m : Memory} {p : Program} {xs : List Int} {n : Nat}
  {γ : GName} {i : Nat} {x : Int} {k : Code} {post : Post} {b c : Block}

theorem Context.nz (h : Context d n m) : 2 < m.blocks.size := by
  obtain ⟨_,a,_⟩ := h.buffer
  exact (Array.getElem?_eq_some_iff.mp a.present).choose

theorem Context.before (h : Context d n m) : (d.target m).before = m := by
  simp only [Layout.target,Site.before,← h.scopes]

theorem Context.old (h : Context d n m) (c : Block) {j : Nat}
    (hb : m.blocks[j]? = some (some b)) : ((d.target m).install c).blocks[j]? = some (some b) :=
  (d.target m).old c j b (by rw [h.before]; exact hb)

theorem Context.ptr (h : Context d n m) {line col : Nat} (c : Block)
    (ne : d.dataId ≠ d.answerId) :
    Eval p (d.ptr line col) ((d.target m).install c) (.ptr base) ((d.target m).install c) := by
  refine eval_ptr (h.old _ h.pointer) ?_ rfl
  simp [Memory.lookup,Site.install,Layout.target,Layout.scope,List.lookup,beq_eq_false_iff_ne.mpr ne,
    Pure.pure,Except.pure]

theorem Context.read (h : Context d n m) (ne : d.dataId ≠ d.answerId)
    (fits : i ≤ 2147483647) (cell : Slot m ⟨2,i⟩ b 0 .int .live (.num x)) :
    Eval p (d.read i) ((d.target m).install c) (.num x) ((d.target m).install c) := by
  obtain ⟨b',a,plain⟩ := h.buffer
  cases Option.some.inj (Option.some.inj (a.present.symm.trans cell.present))
  have slot : Slot ((d.target m).install c) ⟨2,i⟩ b 0 .int .live (.num x) :=
    cell.transport ((h.old c cell.present).trans cell.present.symm) rfl
  have atIndex : Slot ((d.target m).install c) ⟨2,0+i⟩ b 0 .int .live (.num x) := by
    simpa using slot
  have sub := eval_subscript (info := ⟨.int,.lvalue,d.pos 6 16⟩)
    (h.ptr (p := p) (line := 6) (col := 16) c ne)
    (eval_atom (x := ↑i) (pos := d.pos 6 21) (by unfold Fits; omega)) atIndex plain.elements
  simp only [base,Nat.zero_add] at sub
  exact eval_read sub slot (by intro eq; cases eq)

theorem Context.save (h : Context d n m) (ne : d.dataId ≠ d.answerId)
    (room : m.blocks.size < 2^31) (fits : i ≤ 2147483647)
    (cell : Slot m ⟨2,i⟩ b 0 .int .live (.num x)) : Exec p (d.save i) m (d.saved m x) := by
  let s := d.target m
  refine exec_decl_cast (a := s.addr) (mid := s.install s.reservedInt) ?_ (h.read ne fits cell) ?_
  · have small : ¬2147483648 ≤ m.blocks.size := Nat.not_le_of_lt room
    have init : s.before.reserveLocal ⟨s.id,.int,false⟩ = .ok (s.install s.reservedInt,s.addr) := by
      have lt : ¬2147483648 ≤ s.blocks.size := small
      simp [Memory.reserveLocal,Memory.reserve,Site.before,lt]
      rfl
    rw [show s.before = m from h.before] at init
    exact init
  · have nz : s.blocks.size ≠ 0 := by
      change m.blocks.size ≠ 0
      have := h.nz
      omega
    change (s.install s.reservedInt).initScalar s.addr (.num x) = .ok (s.install (s.liveInt x))
    simp [Memory.initScalar,Memory.element,Memory.storageAt,Site.addr,nz,Site.reservedInt,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Site.install,Site.liveInt,
      Array.setIfInBounds,Array.set_push]

theorem save (h : Context d xs.length m) (ne : d.dataId ≠ d.answerId)
    (room : m.blocks.size < 2^31) (fits : xs.length ≤ 2147483647) (read : xs[i]? = some x)
    (next : heap γ (d.saved m x) ∗ slice γ base 0 xs ∗ held γ xs.length ∗
      localInt γ m.blocks.size x ⊢ wp p (.live k [] (d.saved m x)) [] post) :
    heap γ m ∗ slice γ base 0 xs ∗ held γ xs.length ⊢
      wp p (.live (.exec (d.save i) :: k) [] m) [] post := by
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  have nz : (d.target m).blocks.size ≠ 0 := by
    change m.blocks.size ≠ 0
    have := h.nz
    omega
  have issue : heap γ m ⊢ |==> (heap γ (d.saved m x) ∗ localInt γ m.blocks.size x) := by
    have grant := Site.intIssue (γ := γ) (z := x) nz rfl
    rw [h.before] at grant
    exact grant
  unfold base at next ⊢
  apply Reverse.Client.inspect read
  intro b cell
  apply To.wp (h.save ne room (by omega) cell k [])
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,S,F⟩
  imod issue $$ W with ⟨W,X⟩
  imodintro
  iapply next $$ [$W $S $F $X]

end Theseus.Library.Dynamic.Client

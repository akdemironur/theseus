import Theseus.Library.Reverse.Syntax
import Theseus.Logic.Indexed

/-! The reverse loop retains its three declarations, overwrites two cells
of a borrowed range and leaves one expired temporary per iteration. -/

namespace Theseus.Library.Reverse
open Logic.Indexed

structure Vars where
  data : Addr
  n : Addr
  i : Addr
  base : Addr

def Vars.loc (v : Vars) (i : Nat) : Addr := ⟨v.base.block, v.base.index + i⟩

structure At (s : Source) (m : Memory) (v : Vars) (i n : Nat) (bi bn : Block) : Prop where
  dataName : m.lookup s.dataId = .ok (.loc v.data)
  nName : m.lookup s.nId = .ok (.loc v.n)
  iName : m.lookup s.iId = .ok (.loc v.i)
  pointer : ∃ bp, Slot m v.data bp bp.generation (.ptr .int) .live (.ptr v.base)
  right : Slot m v.n bn bn.generation .int .live (.num n)
  left : Slot m v.i bi bi.generation .int .live (.num i)
  apart : [v.data.block, v.n.block, v.i.block, v.base.block].Nodup
  fresh : s.tmpId ∉ [s.dataId, s.nId, s.iId]

def written (b : Block) (a : Addr) (x : Int) : Block :=
  {b with cells := b.cells.insert a.index (.num x)}

def swapped (v : Vars) (i n : Nat) (b : Block) (x y : Int) : Block :=
  written (written b (v.loc i) y) (v.loc (n-1)) x

def after (m : Memory) (v : Vars) (i n : Nat) (bi bn b : Block) (x y : Int) : Memory :=
  let m := put m v.n bn (.num ↑(n-1))
  let m := put m (v.loc i) b (.num y)
  let m := put m (v.loc (n-1)) (written b (v.loc i) y) (.num x)
  let m := put m v.i bi (.num ↑(i+1))
  {m with blocks := m.blocks.push none}

variable {s : Source} {m : Memory} {v : Vars} {i n : Nat} {bi bn b : Block} {x y : Int}

theorem after_size :
    (after m v i n bi bn b x y).blocks.size = m.blocks.size + 1 := by
  simp [after,put]

theorem after_other {j : Nat} (lt : j < m.blocks.size) (ni : v.i.block ≠ j)
    (nn : v.n.block ≠ j) (na : v.base.block ≠ j) :
    (after m v i n bi bn b x y).blocks[j]? = m.blocks[j]? := by
  simp [after,put,Vars.loc,Array.getElem?_push,ni,nn,na,Nat.ne_of_lt lt]

theorem after_base (old : m.blocks[v.base.block]? = some (some b)) (h : At s m v i n bi bn) :
    (after m v i n bi bn b x y).blocks[v.base.block]? = some (some (swapped v i n b x y)) := by
  have lt := (Array.getElem?_eq_some_iff.mp old).choose
  have ne : v.i.block ≠ v.base.block := by have := h.apart; simp at this; exact this.2.2
  simp [after,put,Vars.loc,Array.getElem?_push,ne,Nat.ne_of_lt lt,lt,swapped,written]

theorem At.after (h : At s m v i n bi bn) (b : Block) (x y : Int) :
    At s (Reverse.after m v i n bi bn b x y) v (i+1) (n-1)
      (written bi v.i ↑(i+1)) (written bn v.n ↑(n-1)) := by
  have apart := h.apart
  simp at apart
  obtain ⟨⟨dn,di,da⟩,⟨ni,na⟩,ia⟩ := apart
  refine ⟨h.dataName, h.nName, h.iName, ?_, ?_, ?_, h.apart, h.fresh⟩
  · obtain ⟨bp,hp⟩ := h.pointer
    exact ⟨bp,hp.transport (out := Reverse.after m v i n bi bn b x y) (after_other (Array.getElem?_eq_some_iff.mp hp.present).choose
      (Ne.symm di) (Ne.symm dn) (Ne.symm da)) hp.runtime⟩
  · have lt := (Array.getElem?_eq_some_iff.mp h.right.present).choose
    have store := h.right.after (w := .num ↑(n-1)) trivial
    refine store.transport (out := Reverse.after m v i n bi bn b x y) ?_ h.right.runtime
    simp [Reverse.after,put,Vars.loc,Array.getElem?_push,Ne.symm ni,Ne.symm na,Nat.ne_of_lt lt,lt]
  · have lt := (Array.getElem?_eq_some_iff.mp h.left.present).choose
    have store := h.left.after (w := .num ↑(i+1)) trivial
    refine store.transport (out := Reverse.after m v i n bi bn b x y) ?_ h.left.runtime
    simp [Reverse.after,put,Array.getElem?_push,Nat.ne_of_lt lt,lt]

end Theseus.Library.Reverse

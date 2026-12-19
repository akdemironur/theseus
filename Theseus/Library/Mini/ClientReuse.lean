import Theseus.Library.Mini.ClientRelocate
import Theseus.Library.Mini.ClientRollback

/-! Once the caller restores unlimited credits it grows from an alias,
then relocates successfully. The original pointer bits stay in a frame,
without any claim that the old element is still live. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {c : Views} {g : File} {d : Owners} {q : State} {m : Memory} {x : Item}
  {γ : GName} {p : Program} {k : Code} {w : Word} {Φ : Post} {b : Budget} {R : Assertion}
  {a : Input} {ptr : Saved} {fn pos : String} {arg : Expr} {n : Nat} {v : Value}

theorem reuseRule (spec : Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (pair : Pair a q)
    (ord : Object.Ordinary k) (safe : Safe k) (room : m.blocks.size ≤ 153)
    (next : ∀ u out word, Frame c g d (some ptr) u out → u.plan = q.plan →
      u.contents = [a.x,a.y,a.last] → u.size = 3 → u.cap = a.capacity → out.blocks.size ≤ 242 →
      heap γ out ∗ c.loan γ d u a.funded ∗ R ⊢ wp p (.live k [] out) word Φ) :
    heap γ m ∗ c.loan γ d q (unlimited a.afterMove) ∗ R ⊢
      wp p (.live ((reuse g a).map Instr.exec ++ k) [] m) w Φ := by
  unfold reuse
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  refine aliasPush spec ok h pair ?_ ?_ room ?_
  · exact ord
  · exact safe
  intro u mid word pre shared values size cap frontier
  apply successfulMove spec ok pre size cap ord safe frontier
  intro v out word last same contents amount capacity bound
  exact next _ _ _ last (same.trans shared) (contents.trans values) amount capacity bound

end Theseus.Library.Mini.Caller

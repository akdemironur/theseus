import Theseus.Framework.FieldEffect
import Theseus.Logic.Transfer
import Theseus.Framework.Cleanup
import Theseus.Library.OneField

/-! A destruction contract records the identities of all expired blocks,
the precise private allocation count, and the unchanged footprint. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

structure Expired (m out : Memory) (n : Nat) (retired : Nat → Prop) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + n
  expired : ∀ j : Nat, retired j → out.blocks[j]? = some none
  holes : ∀ j : Nat, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  other : ∀ j : Nat, j < m.blocks.size → ¬ retired j → out.blocks[j]? = m.blocks[j]?

namespace Expired
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {m out : Memory} {n : Nat} {retired : Nat → Prop}
  {P : Assertion} {Q : Ensures} {d : String} {obj : Value} {word : Word} {k : Code} {vs : Stack}

theorem runtime (gone : Expired m out n retired) (rt : m.constantFloor = none) :
    out.constantFloor = none := by simpa [Memory.constantFloor,gone.scopes] using rt

theorem revoke {xs : Batch} (path : Dispose p d obj m out word)
    (gone : Expired m out n retired) (rt : m.constantFloor = none)
    (covers : Covers m xs retired)
    (rights : P ⊢ tickets γ xs) (post : emp ⊢ Q .fall out word) :
    Rule γ p (.live (.destroy d obj :: k) vs m) m P k vs Q := by
  have update := heap.exchange (γ := γ) (ys := []) covers (by simp) (by simp) (by simp)
    gone.other (gone.runtime rt)
  simp only [tickets] at update
  refine Rule.lift (exit := .fall) (out := out) (path k vs) ?_
  iintro ⟨W,H⟩
  ihave A := rights $$ H
  imod update $$ [$W $A] with ⟨W,E⟩
  imodintro
  iframe W
  iapply post $$ E

end Expired

namespace ScalarMember
open Library.OneField
variable {m out : Memory} {s : Site} {p : Program} {d : Definition p} {t : Ty}
  {v : Value} {ss : List Stmt}

structure Live (m : Memory) (s : Site) (t : Ty) (v : Value) : Prop where
  root : s.root ≠ 0
  before : s.root < s.member
  header : m.blocks[s.root]? = some (some (s.header .live))
  cell : Slot m s.field (member s.root 0 t v) 0 t .live v

def owns (s : Site) (j : Nat) := j = s.root ∨ j = s.member

theorem Live.size (h : Live m s t v) : s.member < m.blocks.size :=
  (Array.getElem?_eq_some_iff.mp h.cell.present).choose

theorem Live.enter (h : Live m s t v) :
    MemberSlot (ending m s) s.loc s.field s.cls s.fieldId (s.header .destroying)
      (member s.root 0 t v) 0 t v := by
  have bound := Nat.lt_trans h.before h.size
  refine ⟨⟨h.root,?_,Nat.zero_lt_one,rfl,.inr (.inl rfl),rfl,rfl,rfl,h.cell.runtime⟩,
    ⟨⟨s.fieldId,false,some s.field,0⟩,by simp [Site.header],rfl⟩,h.cell.transport ?_ h.cell.runtime⟩
  · simp [Site.loc,ending,Library.OneField.replace,bound]
  · simp [Site.field,ending,Library.OneField.replace,Nat.ne_of_lt h.before]

theorem dispose (d : Definition p) (h : Live m s t v)
    (shape : d.fn = ⟨d.key,[⟨"this",.ptr (.record s.cls),false⟩],.void,.seq [.block ss],true⟩)
    (named : d.key.isEmpty = false) (scalar : Memory.scalarElement t = true)
    (room : m.blocks.size + 1 ≤ 2^31)
    (run : MethodBody d s.cls s.loc .none .none ss (ending m s) out .unit 1)
    (root : (padded out 1).blocks[s.root]? = some (some (s.header .destroying)))
    (cell : (padded out 1).blocks[s.member]? = some (some (member s.root 0 t v))) :
    Dispose p d.key (.loc s.loc) m (retired (padded out 1) s t v)
      [.entered ⟨s.loc,0,d.key⟩] := by
  intro k vs
  have defn := d.found
  rw [shape] at defn
  refine (Library.OneField.enter (s := s) defn named h.root h.header h.cell.runtime room).trans
    (w := []) ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  have path := run (tail s k) vs
  rw [shape] at path
  refine path.trans (Segment.one rfl rfl |>.trans ?_)
  exact (teardown h.before root cell scalar).trans (Segment.one rfl rfl)

end ScalarMember
end Theseus.Framework

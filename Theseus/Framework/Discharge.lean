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

open Logic Logic.Indexed Library.Method Library.OneField
variable {m : Memory} {s : Site} {t ty : Ty} {v : Value}
  {q : Option Nat} {arr : Bool} {n j : Nat}

def result (m : Memory) (s : Site) (t : Ty) (v : Value) (q : Option Nat) :=
  retired (padded (dropped (ending m s) q) 1) s t v

theorem Live.excludes (h : Live m s t v) (release : Disposable m arr ty n q)
    (owner : owns s j) : q ≠ some j := by
  intro eq
  obtain ⟨b,a,_⟩ := release j eq
  rcases owner with rfl|rfl
  · cases Option.some.inj (Option.some.inj (h.header.symm.trans a.present))
    cases a.storage
  · cases Option.some.inj (Option.some.inj (h.cell.present.symm.trans a.present))
    cases a.storage

theorem Live.retained (h : Live m s t v) (release : Disposable m arr ty n q) :
    Disposable (ending m s) arr ty n q := by
  apply release.transport
  intro j eq _
  have ne : s.root ≠ j := fun e => h.excludes release (.inl e.symm) eq
  simp [ending,Library.OneField.replace,ne]

theorem prior (lt : j < m.blocks.size) (ne : q ≠ some j) :
    (padded (dropped (ending m s) q) 1).blocks[j]? = (ending m s).blocks[j]? := by
  have lt' : j < (dropped (ending m s) q).blocks.size := by
    simp [dropped_size,ending,Library.OneField.replace,lt]
  exact (Object.holes_at lt' 1).trans (dropped_other _ ne)

theorem Live.discharge (h : Live m s t v) (release : Disposable m arr ty n q) :
    Expired m (result m s t v q) 1 (fun j => owns s j ∨ q = some j) := by
  let pre := padded (dropped (ending m s) q) 1
  have base : (dropped (ending m s) q).blocks.size = m.blocks.size := by
    simp [dropped_size,ending,Library.OneField.replace]
  have count : pre.blocks.size = m.blocks.size + 1 := by simp [pre,padded,Object.holes_size,base]
  have size : (result m s t v q).blocks.size = m.blocks.size + 1 := by
    change (retired pre s t v).blocks.size = _
    simp [retired,Library.OneField.replace,count]
  have lower := h.size
  have before := h.before
  have frame : ∀ j, ¬owns s j → (result m s t v q).blocks[j]? = pre.blocks[j]? := by
    intro j ne
    have left : s.root ≠ j := fun e => ne (.inl e.symm)
    have right : s.member ≠ j := fun e => ne (.inr e.symm)
    change (retired pre s t v).blocks[j]? = _
    simp [retired,Library.OneField.replace,left,right]
  refine ⟨?_,size,?_,?_,?_⟩
  · cases q <;> rfl
  · rintro j (owner|eq)
    · change (retired pre s t v).blocks[j]? = _
      rcases owner with rfl|rfl
      · simp [retired,Library.OneField.replace,count,Ne.symm (Nat.ne_of_lt before),
          show s.root < m.blocks.size + 1 by omega]
      · simp [retired,Library.OneField.replace,count,show s.member < m.blocks.size + 1 by omega]
    · obtain ⟨_,a,_⟩ := release j eq
      have lt := (Array.getElem?_eq_some_iff.mp a.present).choose
      rw [frame j (fun owned => h.excludes release owned eq)]
      exact (Object.holes_at (base.symm ▸ lt) 1).trans ((h.retained release).expired eq)
  · intro j lo hi
    rw [frame j (by unfold owns; omega)]
    exact (Changes.holes (dropped (ending m s) q) 1 (fun _ => False)).retired j
      (base.symm ▸ lo) (by change j < pre.blocks.size; omega)
  · intro j lt ne
    have diff : s.root ≠ j := fun eq => ne (.inl (.inl eq.symm))
    rw [frame j (fun own => ne (.inl own))]
    exact (prior lt (s := s) (fun eq => ne (.inr eq))).trans
      (by simp [ending,Library.OneField.replace,diff])

theorem finalizer {p : Program} (d : Definition p) (h : Live m s t v)
    (release : Disposable m arr ty n q) {ss : List Stmt}
    (shape : d.fn = ⟨d.key,[⟨"this",.ptr (.record s.cls),false⟩],.void,.seq [.block ss],true⟩)
    (named : d.key.isEmpty = false) (scalar : Memory.scalarElement t = true)
    (room : m.blocks.size + 1 ≤ 2^31)
    (body : MethodBody d s.cls s.loc .none .none ss (ending m s) (dropped (ending m s) q) .unit 1) :
    Dispose p d.key (.loc s.loc) m (result m s t v q) [.entered ⟨s.loc,0,d.key⟩] := by
  apply dispose d h shape named scalar room body
  · exact (prior (Nat.lt_trans h.before h.size) (h.excludes release (.inl rfl))).trans
      h.enter.direct.present
  · exact (prior h.size (h.excludes release (.inr rfl))).trans h.enter.cell.present

end Theseus.Framework.ScalarMember

import Theseus.Library.Mini.TrackedMoveAPI
import Theseus.Library.Mini.TrackedInit
import Theseus.Library.Comparison
import Theseus.Library.ReferenceExit

/-! A move changes the payload alone. The two plan pointers stay with
their original objects. These write rules also apply during construction. -/
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed

variable {x y : Item} {q r : Plan} {m : Memory} {p : Program} {id : String}

def replace (m : Memory) (x : Item) (v : Int) :=
  put m x.payload (OneField.member x.root 0 .int (.num x.value)) (.num v)

theorem update (h : ItemAt m q x) (v : Int) :
    ItemAt (replace m x v) q (changed x v) := by
  have rt := h.plan.runtime
  have hdr := h.layout.direct.transport (out := replace m x v)
    (by simp [replace,put,Item.loc,Item.payload]) rt
  have ptr := h.plan.transport (out := replace m x v)
    (by simp [replace,put,Item.plan,Item.payload]) rt
  have written := h.payload.after (w := .num v) trivial
  exact ⟨⟨hdr,⟨_,written.present⟩,⟨_,ptr.present⟩⟩,written,ptr⟩

theorem other (h : ItemAt m r y) (v : Int) (outside : ¬ y.owns x.payload.block) :
    ItemAt (replace m x v) r y :=
  h.transport (fun j own _ => by
    have ne : x.payload.block ≠ j := by rintro rfl; contradiction
    simp [replace,put,ne]) h.plan.runtime

theorem effect (h : ItemAt m q x) (v : Int) :
    Changes m (replace m x v) 0 x.owns :=
  Changes.write h.payload _ (by simp [Item.owns,Item.payload])

theorem source (h : Members m q x) (name : m.lookup id = .ok (.loc x.loc)) (pos : String) :
    Eval p (Source.sourceField pos id Source.value) m (.loc x.payload) m := by
  obtain ⟨_,d,fields⟩ := h.root
  refine Eval.member (Eval.var name) (d.member
    (f := ⟨"d5",false,some x.payload,0⟩) ?_ rfl)
  rw [fields]
  rfl

theorem reset (h : Members m q x) (name : m.lookup id = .ok (.loc x.loc)) (pos rhs : String) :
    Exec p (Source.resetSource pos rhs id) m (replace m x 0) := by
  have z : Eval p (.lit (Source.info rhs) 0) m (.num 0) m := by
    rw [← show literal (Source.info rhs) 0 = .num 0 by simp only [literal,Source.info]; rfl]
    exact Eval.lit
  exact Exec.discard (eval_assign z (source h name pos) h.payload)

theorem assign_value (dst : Members m q x) (src : Members m r y)
    (recv : Receiver m x) (name : m.lookup "d9" = .ok (.loc y.loc)) :
    Exec p Source.transferValue m (replace m x y.value) := by
  obtain ⟨_,d,fields⟩ := dst.root
  have lhs : Eval p (Source.field "34:7" Source.value trackedTy) m (.loc x.payload) m := by
    refine Eval.member (dst.self recv) (d.member
      (f := ⟨"d5",false,some x.payload,0⟩) ?_ rfl)
    rw [fields]
    rfl
  exact Exec.discard (eval_assign (src.read_value name) lhs dst.payload)

namespace Transfer

def arg (y : Item) := Method.Arg.record "d9" trackedCls y.loc
abbrev inside (m : Memory) (x y : Item) := Method.body trackedCls x.loc (arg y) m

theorem moved_from (src : ItemAt m r y)
    (apart : ∀ j, x.owns j → ¬y.owns j) :
    ItemAt (replace m x y.value) r y :=
  other src _ (apart _ (by simp [Item.owns,Item.payload]))

def transfer (m : Memory) (x y : Item) := replace (replace m x y.value) y 0

theorem branch (dst : ItemAt m q x) (src : ItemAt m r y)
    (apart : ∀ j, x.owns j → ¬y.owns j) :
    Exec p Source.assignBody (inside m x y) (inside (transfer m x y) x y) := by
  have d := (Members.dynamic dst).in_body (arg := arg y)
  have s : Members (inside m x y) r y :=
    (Members.dynamic src).transport (fun _ _ lt => Method.prior lt) d.plan.runtime
  have recv := receiver (arg := arg y) (Members.dynamic dst) (by change "d9" ≠ "this"; decide)
  have name : (inside m x y).lookup "d9" = .ok (.loc y.loc) := rfl
  have one := assign_value (p := p) (d.transport (out := (inside m x y).enter)
    (fun _ _ _ => rfl) d.plan.runtime) (s.transport (fun _ _ _ => rfl) s.plan.runtime)
    recv.inner name
  let mid := replace m x y.value
  have eq : replace (inside m x y).enter x y.value = (inside mid x y).enter := by
    change (replace (inside m x y) x y.value).enter = _
    unfold mid replace inside
    rw [Method.put_body dst.payload]
  rw [eq] at one
  have t := moved_from src apart
  have a : Members (inside mid x y).enter r y :=
    (Members.dynamic t).transport (fun _ _ lt =>
      Method.prior (cls := trackedCls) (a := x.loc) (arg := arg y) lt)
      t.plan.runtime
  have two := reset (p := p) (id := "d9") a rfl "35:7" "35:17"
  have eq' : replace (inside mid x y).enter y 0 = (inside (transfer m x y) x y).enter := by
    change (replace (inside mid x y) y 0).enter = _
    change (put (inside mid x y) y.payload (OneField.member y.root 0 .int (.num y.value)) (.num 0)).enter = _
    unfold inside
    rw [Method.put_body (m := mid) t.payload]
    rfl
  rw [eq'] at two
  intro k vs
  exact Arguments.block.trans ((one _ _).trans ((two _ _).trans (To.leave rfl)))

end Transfer
end Theseus.Library.Mini.Tracked

import Theseus.Library.RefArray.Model
import Theseus.Library.RefArray.Syntax
import Theseus.Library.Direct
import Theseus.Library.Padding

/-! A live one-member aggregate borrows a distinct live array of pointer
slots. Taking a slot address uses the storage bound and does not read
the pointee or require a unique pointer value. -/
namespace Theseus
open Logic Logic.Indexed Logic.Iter

theorem Logic.Iter.Live.index {m : Memory} {o : Owner} {p : Program}
    {info : Info} {l r : Expr} {j : Nat} (h : Live m o) (bound : j < o.size)
    (ptr : Eval p l m (.ptr (o.addr 0)) m) (idx : Eval p r m (.num j) m) :
    Eval p (.binary info "[]" l r) m (.loc (o.addr j)) m := by
  have off := h.offset (i := 0) (j := j) (by omega)
  rw [Nat.zero_add] at off
  have ok : binaryOp m info.ty "[]" (.ptr (o.addr 0)) (.num j) = .ok (m,.loc (o.addr j)) := by
    simp [binaryOp,show isAssign "[]" = false by rfl,binaryValue,off,h.designate bound,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  intro k vs
  refine To.step (u := .live (.eval l :: .eval r :: .binary info "[]" false :: k) vs m) rfl rfl ?_
  refine (ptr _ _).trans ((idx _ _).trans (Segment.one ?_ rfl))
  change [applyBinary info "[]" false k (.num j :: .ptr (o.addr 0) :: vs) m] = _
  simp [applyBinary,operands,ok]

namespace Library.RefArray

structure Layout (m : Memory) (d : Template) (s : Site) : Prop where
  root : ∃ b, Method.Direct m s.loc b d.cls ∧ b.phase = .live ∧
    ∃ f, b.fields.find? (·.id == d.field) = some f ∧ f.binding = some s.field
  data : ∃ c, Slot m s.field c s.generation d.dataTy .live (.ptr s.base)
  storage : Live m s.storage
  scalar : s.storage.ty = d.ptr
  size : s.storage.size = d.capacity
  root_away : ¬s.writes s.loc.block
  data_away : ¬s.writes s.field.block

variable {m out : Memory} {d : Template} {s : Site} {p : Program} {n j : Nat}
  {id pos other : String} {arg : Method.Arg}

namespace Layout

theorem runtime (h : Layout m d s) : m.constantFloor = none := h.storage.runtime
theorem address (h : Layout m d s) : m.address (.loc s.loc) = .ok (.ptr s.loc) :=
  h.root.choose_spec.1.address

theorem transport (h : Layout m d s)
    (keep : ∀ k, k < m.blocks.size → out.blocks[k]? = m.blocks[k]?)
    (rt : out.constantFloor = none) : Layout out d s := by
  obtain ⟨b,direct,live,bind⟩ := h.root
  obtain ⟨c,slot⟩ := h.data
  refine {h with
    root := ⟨_,direct.transport (keep _ ?_) rt,live,bind⟩
    data := ⟨_,slot.transport (keep _ ?_) rt⟩
    storage := h.storage.transport (keep _ h.storage.bound) rt}
  · exact (Array.getElem?_eq_some_iff.mp direct.present).choose
  · exact (Array.getElem?_eq_some_iff.mp slot.present).choose

theorem preserve (h : Layout m d s) (step : Changes m out n s.writes) : Layout out d s := by
  obtain ⟨b,direct,live,bind⟩ := h.root
  obtain ⟨c,slot⟩ := h.data
  have rt := step.runtime h.runtime
  refine {h with
    root := ⟨_,direct.transport (step.same _ ?_ h.root_away) rt,live,bind⟩
    data := ⟨_,slot.transport (step.same _ ?_ h.data_away) rt⟩
    storage := h.storage.preserve step}
  · exact (Array.getElem?_eq_some_iff.mp direct.present).choose
  · exact (Array.getElem?_eq_some_iff.mp slot.present).choose

theorem pad (h : Layout m d s) : Layout (Method.padded m n) d s :=
  h.preserve (Changes.holes m n _)

theorem data_read (h : Layout m d s) (distinct : arg.distinct) :
    let mid := Method.body d.cls s.loc arg m
    Eval p (Source.data d pos) mid (.ptr s.base) mid := by
  obtain ⟨b,direct,_,f,find,bind⟩ := h.root
  obtain ⟨c,slot⟩ := h.data
  exact eval_read (Eval.member (direct.self distinct) (direct.inside.member find bind))
    (Method.slot slot) (by intro eq; cases eq)

theorem index (h : Layout m d s) (distinct : id ≠ "this") (bound : j < d.capacity) :
    let mid := Method.body d.cls s.loc (.val id j) m
    Eval p (Source.index d id pos other) mid (.loc (s.addr j)) mid := by
  have move := h.storage.transport (Method.prior (cls := d.cls) (a := s.loc)
    (arg := .val id j) h.storage.bound) (Method.runtime h.runtime)
  exact move.index (h.size.symm ▸ bound) (h.data_read distinct) (Method.val h.runtime)

end Layout

theorem Template.at_direct (d : Template) : isVirtual d.atFn = false := by
  simp only [isVirtual,atFn,String.toList_append]
  rfl

theorem Template.slot_direct (d : Template) : isVirtual d.slotFn = false := by
  simp only [isVirtual,slotFn,String.toList_append]
  rfl

theorem Template.size_direct (d : Template) : isVirtual d.sizeFn = false := by
  simp only [isVirtual,sizeFn,String.toList_append]
  rfl

theorem Template.exchange_direct (d : Template) : isVirtual d.exchangeFn = false := by
  simp only [isVirtual,exchangeFn,String.toList_append]
  rfl

end Library.RefArray
end Theseus

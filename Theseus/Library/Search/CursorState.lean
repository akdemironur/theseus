import Theseus.Library.Search.Syntax
import Theseus.Library.Direct
import Theseus.Library.Padding
import Theseus.Logic.IteratorRules

/-! The cursor is an automatic record distinct from its pointee.
Changing its position updates only the pointer member. -/
namespace Theseus.Library.Search
open Logic Logic.Iter Logic.Indexed

structure CursorSite where
  loc : Addr
  field : Addr
  generation : Nat

structure CursorAt (m : Memory) (d : Template) (s : CursorSite) (pos : Position)
    (b c : Block) : Prop where
  object : Method.Direct m s.loc b d.cls
  live : b.phase = .live
  binding : ∃ f, b.fields.find? (·.id == d.posField) = some f ∧ f.binding = some s.field
  pointer : Slot m s.field c s.generation d.ptr .live (.ptr pos.addr)
  scalar : pos.owner.ty = d.elem
  extent : pos.owner.size = d.capacity

variable {m out : Memory} {d : Template} {s u : CursorSite} {pos stop : Position}
  {b c z y : Block} {n : Nat} {p : Program} {a : Addr} {arg : Method.Arg}

namespace CursorAt

theorem transport (h : CursorAt m d s pos b c)
    (same : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : CursorAt out d s pos b c :=
  {h with
    object := h.object.transport (same _ (Array.getElem?_eq_some_iff.mp h.object.present).choose) rt
    pointer := h.pointer.transport (same _ (Array.getElem?_eq_some_iff.mp h.pointer.present).choose) rt}

theorem inside (h : CursorAt m d s pos b c) :
    CursorAt (Method.body d.cls a arg m) d s pos b c :=
  h.transport (fun _ lt => Method.prior lt) (Method.runtime h.object.runtime)

theorem pad (h : CursorAt m d s pos b c) :
    CursorAt (Method.padded m n) d s pos b c :=
  h.transport (fun _ lt => Object.holes_at lt n) h.object.runtime

theorem member (h : CursorAt m d s pos b c) :
    m.member (.loc s.loc) d.posField = .ok (.loc s.field) :=
  h.object.member h.binding.choose_spec.1 h.binding.choose_spec.2

theorem field (h : CursorAt m d s pos b c) (distinct : arg.distinct) (site : String) :
    let mid := Method.body d.cls s.loc arg m
    Eval p (Source.posField d site (Source.self d site site)) mid (.loc s.field) mid :=
  Eval.member (h.object.self distinct) h.inside.member

theorem read (h : CursorAt m d s pos b c) (distinct : arg.distinct) (site : String) :
    let mid := Method.body d.cls s.loc arg m
    Eval p (Source.posRead d site (Source.self d site site)) mid (.ptr pos.addr) mid :=
  eval_read (h.field distinct site) (Method.slot h.pointer) (by intro eq; cases eq)

theorem lookup {id : String} :
    (Method.body d.cls a (.record id d.cls s.loc) m).lookup id = .ok (.loc s.loc) := by
  simp [Method.body,Memory.enter,Method.frame,Method.scope,Method.Arg.names,
    Memory.lookup,List.findSome?,List.lookup]
  rfl

theorem read_arg (h : CursorAt m d s pos b c) (id site : String) :
    let mid := Method.body d.cls a (.record id d.cls s.loc) m
    Eval p (Source.posRead d site (Source.var site id d.cursorTy)) mid (.ptr pos.addr) mid :=
  eval_read (Eval.member (Eval.var lookup) h.inside.member) (Method.slot h.pointer)
    (by intro eq; cases eq)

theorem root_ne (h : CursorAt m d s pos b c) (other : CursorAt m d u stop z y) :
    s.field.block ≠ u.loc.block := by
  intro eq
  have slot := h.pointer.present
  rw [eq,other.object.present] at slot
  cases Option.some.inj (Option.some.inj slot)
  have ty := h.pointer.ty
  rw [other.object.ty] at ty
  cases ty

theorem keep (h : CursorAt m d s pos b c) (other : CursorAt m d u stop z y)
    (away : s.field.block ≠ u.field.block) (v : Value) :
    CursorAt (put m s.field c v) d u stop z y :=
  {other with
    object := other.object.transport (by simp [put,h.root_ne other]) h.object.runtime
    pointer := other.pointer.transport (by simp [put,away]) h.object.runtime}

theorem advance (h : CursorAt m d s pos b c) :
    CursorAt (put m s.field c (.ptr pos.next.addr)) d s pos.next b
      {c with cells := c.cells.insert s.field.index (.ptr pos.next.addr)} :=
  ⟨h.object.transport (by simp [put,h.root_ne h]) h.object.runtime,h.live,h.binding,
    h.pointer.after trivial,h.scalar,h.extent⟩

end CursorAt

theorem span_body (h : Span m pos stop) :
    Span (Method.body d.cls a arg m) pos stop :=
  ⟨h.same,h.ordered,⟨h.lastValid.live.transport (Method.prior h.lastValid.live.bound)
    (Method.runtime h.lastValid.live.runtime),h.lastValid.bound⟩⟩

theorem Template.read_direct (d : Template) : isVirtual d.opRead = false := by
  simp only [isVirtual,opRead,String.toList_append]
  rfl

theorem Template.inc_direct (d : Template) : isVirtual (d.opInc) = false := by
  simp only [isVirtual,opInc,String.toList_append]
  rfl

theorem Template.eq_direct (d : Template) : isVirtual (d.opEq) = false := by
  simp only [isVirtual,opEq,String.toList_append]
  rfl

theorem Template.ne_direct (d : Template) : isVirtual (d.opNe) = false := by
  simp only [isVirtual,opNe,String.toList_append]
  rfl

theorem Template.fn_direct (d : Template) (mode : Mode) : isVirtual (d.fn mode) = false := by
  simp only [isVirtual,fn,String.toList_append]
  rfl

end Theseus.Library.Search

import Theseus.Library.Ring.Nested
import Theseus.Library.Ring.Removal
import Theseus.Library.QueueModel
import Theseus.Logic.Changes

/-! The full-push and pop helpers share one normalized head update.
Only the pop helper subsequently decrements the size. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular

def incrementFrontName :=
  "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE16increment_front_Ev"
def rotateName :=
  "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE25increment_front_and_back_Ev"

namespace Source

def one (site : String) : Expr :=
  .cast (info site .ulong) "IntegralCast" (.lit (info site .int) 1)

def stepHead (target call arg inc : String) : Stmt :=
  .eval (.binary (info target .ulong .lvalue) "=" (field target headId .ulong)
    (.call (info call .ulong) normalizeName
      [constAddress call,.binary (info arg .ulong) "+" (read arg headId) (one inc)]))

def decrement : Stmt :=
  .eval (.unary (info "880:9" .ulong .lvalue) "--" false (field "880:11" sizeId .ulong))

variable {p : Program} (link : Header.Linked library p)
include link

theorem rotate_def : p.funcs.find? (·.name == rotateName) =
    some (action rotateName [stepHead "901:9" "901:23" "901:35" "901:49"]) :=
  link.function rfl

theorem incrementFront_def : p.funcs.find? (·.name == incrementFrontName) =
    some (action incrementFrontName [stepHead "879:9" "879:23" "879:34" "879:48",decrement]) :=
  link.function rfl

end Source

variable {m : Memory} {p : Program} {a d z : Addr} {b c u : Block}
  {g h count head cap : Nat} {i : Info} {k : Code} {vs stack : Stack} {order : List Nat}

def shifted (m : Memory) (d : Addr) (c : Block) (cap head : Nat) :=
  put m d c (.num (slot cap head 1))

def rotationEvents (m : Memory) : Logic.Word := [.adopted ⟨⟨m.blocks.size+4,0⟩,0,""⟩]

theorem step_head (link : Header.Linked library p) (r : Receiver m a b ringName)
    (direct : b.arraySite = none) (capacity : Word m b capacityId cap)
    (field : ∃ f, b.fields.find? (·.id == headId) = some f ∧ f.binding = some d)
    (index : Slot m d c g .ulong .live (.num head)) (bound : head < cap)
    (limit : cap < 2^64) (phase : Object.Ordinary k) (space : m.blocks.size + 8 ≤ 2^31)
    (target call arg inc : String) :
    Segment p (.live (.exec (Source.stepHead target call arg inc) :: k) vs (localMem a m))
      (.live k vs (nested a .none (shifted m d c cap head) 7)) (rotationEvents m) := by
  obtain ⟨f,hf,fd⟩ := field
  let mid := localMem a m
  have size : mid.blocks.size = m.blocks.size + 1 := by
    simp [mid,Memory.enter,Method.frame_size,Method.Arg.cost]
  have read : Eval p (Source.read arg headId) mid (.num head) mid :=
    r.read ⟨f,d,c,g,hf,fd,index⟩ arg
  have next : Eval p (.binary (Source.info arg .ulong) "+" (Source.read arg headId)
      (Source.one inc)) mid (.num (head+1 : Nat)) mid :=
    Eval.binary (x := head) (y := ↑(1:Nat)) read (Eval.cast Eval.lit (by decide) (by rfl'))
      rfl rfl rfl (size_add (d := 1) (by omega))
  have seen : rotationEvents m = Tag.events (normBody mid a (head+1)) := by
    rw [normalize_events,size]
    rfl
  unfold shifted nested
  rw [seen,← Method.put_inside index]
  refine assign_stmt (out := Method.padded mid 7)
    (v := .num (slot cap head 1)) ?_
    (r.fieldAt (arg := .none) (n := 7) trivial hf fd target .ulong)
    (Method.slot_pad (Method.slot index))
  exact normalize_expr link r.inside direct (word_body (a := a) (arg := .none) (n := 0) capacity)
    (by omega) (r.constAddress (arg := .none) (n := 0) direct trivial call) next
    (fun m v => phase m v) (by change mid.blocks.size + 7 ≤ 2^31; omega)

theorem rotate (link : Header.Linked library p) (r : Receiver m a b ringName)
    (direct : b.arraySite = none) (capacity : Word m b capacityId cap)
    (field : ∃ f, b.fields.find? (·.id == headId) = some f ∧ f.binding = some d)
    (index : Slot m d c g .ulong .live (.num head)) (bound : head < cap)
    (limit : cap < 2^64) (hd : gather order stack = ([.ptr a],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + 8 ≤ 2^31) :
    Segment p (.live (.invoke i rotateName order :: k) stack m)
      (.live k (.unit :: vs) (Method.padded (shifted m d c cap head) 8)) (rotationEvents m) := by
  refine (startAction r rfl (Source.rotate_def link) hd phase (by omega)).trans ?_
  refine (step_head (k := exitCode rotateName .void k)
    link r direct capacity field index bound limit (fun m v => phase m v)
    space "901:9" "901:23" "901:35" "901:49").follow ?_
  exact finishPaddedAction rfl (by decide)

theorem increment_front (link : Header.Linked library p) (r : Receiver m a b ringName)
    (direct : b.arraySite = none) (capacity : Word m b capacityId cap)
    (field : ∃ f, b.fields.find? (·.id == headId) = some f ∧ f.binding = some d)
    (index : Slot m d c g .ulong .live (.num head)) (bound : head < cap)
    (used : ∃ f, b.fields.find? (·.id == sizeId) = some f ∧ f.binding = some z)
    (size : Slot m z u h .ulong .live (.num count)) (apart : d.block ≠ z.block)
    (positive : 0 < count) (valid : count ≤ cap) (limit : cap < 2^64)
    (hd : gather order stack = ([.ptr a],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + 8 ≤ 2^31) :
    Segment p (.live (.invoke i incrementFrontName order :: k) stack m)
      (.live k (.unit :: vs)
        (Method.padded (put (shifted m d c cap head) z u (.num (count-1 : Nat))) 8))
      (rotationEvents m) := by
  let mid := shifted m d c cap head
  have live : Receiver mid a b ringName := r.afterWord index _
  have after : Slot mid z u h .ulong .live (.num count) :=
    size.transport (by simp [mid,shifted,put,apart]) live.runtime
  obtain ⟨f,hf,fz⟩ := used
  have edit : Exec p Source.decrement (nested a .none mid 7)
      (nested a .none (put mid z u (.num (count-1 : Nat))) 7) := by
    unfold nested
    rw [← Method.put_inside after]
    exact Exec.discard (Eval.size_dec (n := count)
      (live.fieldAt (arg := .none) (n := 7) trivial hf fz "880:11" .ulong)
      rfl (Method.slot_pad (Method.slot after)) positive (by omega))
  refine (startAction r rfl (Source.incrementFront_def link) hd phase (by omega)).trans ?_
  refine (step_head (k := .exec Source.decrement :: exitCode incrementFrontName .void k)
    link r direct capacity field index bound limit (fun m v => phase m v)
    space "879:9" "879:23" "879:34" "879:48").follow ?_
  exact (edit _ _).trans (finishPaddedAction rfl (by decide))

end Theseus.Library.Ring

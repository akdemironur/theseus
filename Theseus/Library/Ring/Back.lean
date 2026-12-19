import Theseus.Library.Ring.Rotate

/-! The back reference is computed after the head or count change.
Both orders of pointer addition evaluate normalization and preserve
the adoption event. Forming the glvalue needs an in-bounds range.
Reading or replacing its element needs the separate cell ticket. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular

def backRefName :=
  "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE5back_Ev"

namespace Source

def backIndex : Expr :=
  .binary (info "869:39" .ulong) "-"
    (.binary (info "869:39" .ulong) "+" (read "869:39" headId) (read "869:53" sizeId))
    (one "869:62")

def backOffset : Expr :=
  .call (info "869:28" .ulong) normalizeName [constAddress "869:28",backIndex]

def backSum : Expr :=
  .binary (info "869:19" (.ptr .int)) "+" (readData "869:19") backOffset

def backRef : Expr := .unary (info "869:16" .int .lvalue) "*" false backSum

theorem backRef_def {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == backRefName) = some (observer backRefName .int backRef) :=
  link.function rfl

end Source

variable {p : Program} {m : Memory} {a base : Addr} {b : Block} {head count cap j : Nat}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

theorem range_designate (range : Range m base cap) (bound : j < cap) :
    m.designate (.ptr (advance base j)) = .ok (.loc (advance base j)) := by
  obtain ⟨b,present,ty,el,le⟩ := range.allocated
  have element : m.element (advance base j) = .ok b := by
    simp [Memory.element,Memory.storageAt,advance,range.nz,present,show base.index+j < b.size by omega]
  simp [Memory.designate,element,ty,Memory.deref,el,Bind.bind,Except.bind]
  rfl

theorem Receiver.readDataAt {arg : Method.Arg} {n : Nat} (h : Receiver m a b ringName)
    (distinct : arg.distinct) (data : Data m b base) (site : String) :
    let mid := nested a arg m n
    Eval p (Source.readData site) mid (.ptr base) mid := by
  obtain ⟨f,d,c,g,hf,hd,slot⟩ := data
  exact eval_read (h.fieldAt distinct hf hd site (.ptr .int))
    (Method.slot_pad (Method.slot slot)) (by intro e; cases e)

theorem back_index (h : Receiver m a b ringName) (index : Word m b headId head)
    (size : Word m b sizeId count) (positive : 0 < count) (fits : head + count < 2^64) :
    Eval p Source.backIndex (localMem a m) (.num (head+(count-1) : Nat)) (localMem a m) := by
  rw [show head+(count-1) = head+count-1 by omega]
  exact Eval.binary (x := ↑(head+count : Nat)) (y := ↑(1:Nat))
    (Eval.binary (h.read index "869:39") (h.read size "869:53") rfl rfl rfl (size_add fits))
    (Eval.cast Eval.lit (by decide) (by rfl')) rfl rfl rfl
    (size_sub (d := 1) (by omega) fits)

theorem back_offset (link : Header.Linked library p) (h : Receiver m a b ringName)
    (direct : b.arraySite = none) (index : Word m b headId head) (size : Word m b sizeId count)
    (capacity : Word m b capacityId cap) (pos : 0 < cap)
    (positive : 0 < count) (fits : head + count < 2^64)
    (phase : Object.Ordinary k) (space : m.blocks.size + 8 ≤ 2^31) :
    Segment p (.live (.eval Source.backOffset :: k) vs (localMem a m))
      (.live k (.num (slot cap head (count-1)) :: vs) (nested a .none m 7))
      (rotationEvents m) := by
  have seen : rotationEvents m =
      Tag.events (normBody (localMem a m) a (head+(count-1))) := by
    rw [normalize_events]
    simp [rotationEvents,Memory.enter,Method.frame_size,Method.Arg.cost]
  rw [seen]
  refine normalize_expr link h.inside direct (word_body (a := a) (arg := .none) (n := 0) capacity)
    pos (h.constAddress (arg := .none) (n := 0) direct trivial "869:28")
    (back_index h index size positive fits) phase ?_
  simpa [Memory.enter,Method.frame_size,Method.Arg.cost] using space

private theorem pointer_sum {rev : Bool} (range : Range m base cap) (bound : j < cap) :
    To p (.live (.binary (Source.info "869:19" (.ptr .int)) "+" rev :: k)
      (if rev then .ptr base :: .num j :: vs else .num j :: .ptr base :: vs) m)
      (.live k (.ptr (advance base j) :: vs) m) := by
  have ok : binaryOp m (.ptr .int) "+" (.ptr base) (.num j) = .ok (m,.ptr (advance base j)) := by
    simp [binaryOp,show isAssign "+" = false by rfl,binaryValue,range.offset (Nat.le_of_lt bound),
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine Segment.one ?_ rfl
  cases rev
  · change [applyBinary (Source.info "869:19" (.ptr .int)) "+" false k
      (.num j :: .ptr base :: vs) m] = _
    simp [applyBinary,operands,Source.info,ok]
  · change [applyBinary (Source.info "869:19" (.ptr .int)) "+" true k
      (.ptr base :: .num j :: vs) m] = _
    simp [applyBinary,operands,Source.info,ok]

theorem back_pointer (link : Header.Linked library p) (h : Receiver m a b ringName)
    (direct : b.arraySite = none) (index : Word m b headId head) (size : Word m b sizeId count)
    (capacity : Word m b capacityId cap) (pos : 0 < cap)
    (positive : 0 < count) (fits : head + count < 2^64) (data : Data m b base)
    (range : Range m base cap) (phase : Object.Ordinary k) (space : m.blocks.size + 8 ≤ 2^31) :
    Segment p (.live (.eval Source.backSum :: k) vs (localMem a m))
      (.live k (.ptr (advance base (slot cap head (count-1))) :: vs) (nested a .none m 7))
      (rotationEvents m) := by
  let add := Source.info "869:19" (.ptr .int)
  have r : Range (nested a .none m 7) base cap :=
    (Changes.holes (localMem a m) 7 (fun _ => False)).range (bodyRange range)
  have valid := slot_bound pos head (count-1)
  apply Segment.next (w := []) (v := rotationEvents m) (fun _ _ => rfl)
  intro t step
  have choices := CoreLife.mem_outgoing.mpr step
  change t ∈ [State.live (.eval (Source.readData "869:19") :: .eval Source.backOffset ::
    .binary add "+" false :: k) vs (localMem a m),
    State.live (.eval Source.backOffset :: .eval (Source.readData "869:19") ::
    .binary add "+" true :: k) vs (localMem a m)] at choices
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
  rcases choices with rfl|rfl
  · refine (h.readData data "869:19" _ _).trans ?_
    exact (back_offset (k := .binary add "+" false :: k) link h direct index size capacity
      pos positive fits (fun m v => phase m v) space).follow (pointer_sum (rev := false) r valid)
  · refine (back_offset (k := .eval (Source.readData "869:19") :: .binary add "+" true :: k)
      link h direct index size capacity pos positive fits (fun m v => phase m v) space).follow ?_
    exact (h.readDataAt (arg := .none) (n := 7) trivial data "869:19" _ _).trans
      (pointer_sum (rev := true) r valid)

theorem back_ref (link : Header.Linked library p) (h : Receiver m a b ringName)
    (direct : b.arraySite = none) (index : Word m b headId head) (size : Word m b sizeId count)
    (capacity : Word m b capacityId cap) (pos : 0 < cap)
    (positive : 0 < count) (fits : head + count < 2^64) (data : Data m b base)
    (range : Range m base cap) (hd : gather order stack = ([.ptr a],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + 8 ≤ 2^31) :
    Segment p (.live (.invoke i backRefName order :: k) stack m)
      (.live k (.loc (advance base (slot cap head (count-1))) :: vs) (Method.padded m 8))
      (rotationEvents m) := by
  let tail := Instr.jump .ret :: exitCode backRefName .int k
  let unary := Instr.unary (Source.info "869:16" .int .lvalue) "*" false
  refine (Method.enter_checked (arg := .none) (cls := ringName)
    (code := .seq [.block [.ret (some Source.backRef)]]) (result := .int) (barrier := true) rfl
    (Source.backRef_def link) (phase _ _) h.runtime (by change m.blocks.size + 1 ≤ 2^31; omega)
    trivial h.mostDerived h.checkCall h.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine Segment.lead (u := .live (.eval Source.backRef :: tail) vs (localMem a m)) rfl rfl ?_
  refine Segment.lead (u := .live (.eval Source.backSum :: unary :: tail) vs (localMem a m))
    rfl rfl ?_
  refine (back_pointer (k := unary :: tail) link h direct index size capacity pos positive fits
    data range (fun m v => phase m v) space).follow ?_
  let target := advance base (slot cap head (count-1))
  let mid := nested a .none m 7
  refine To.step (u := .live tail (.loc target :: vs) mid) ?_ rfl ?_
  · have r : Range mid base cap :=
      (Changes.holes (localMem a m) 7 (fun _ => False)).range (bodyRange range)
    have des : mid.designate (.ptr target) = .ok (.loc target) :=
      range_designate r (slot_bound pos _ _)
    change [applyUnary (Source.info "869:16" .int .lvalue) "*" false tail
      (.ptr target :: vs) mid] = _
    simp [applyUnary,unaryOp,pop,checked,des,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.loc target :: vs)
    (Method.padded (Method.frame ringName a .none m) 7)) rfl rfl ?_
  exact (Method.leave_padded (arg := .none) rfl 7).trans (Segment.one rfl rfl)

end Theseus.Library.Ring

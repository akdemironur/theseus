import Theseus.Library.Ring.Access

/-! The selected iterator dereference delegates to at_. Its offset is
normalized in the upstream implementation before the left-to-right
subscript designates a live element. The result is an lvalue. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular

def atName := "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE3at_Em"

namespace Source

def atSum : Expr :=
  .binary (info "849:35" .ulong) "+" (read "849:35" headId) (readVar "849:49" "d15" .ulong)

def atOffset : Expr :=
  .call (info "849:24" .ulong) normalizeName [constAddress "849:24",atSum]

def atValue : Expr :=
  .binary (info "849:16" .int .lvalue) "[]" (readData "849:16") atOffset

theorem at_def {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == atName) =
      some ⟨atName,IndexFrame.params "d15" none,.int,.seq [.block [.ret (some atValue)]],true⟩ :=
  link.function rfl

end Source

variable {p : Program} {m : Memory} {a base : Addr} {b : Block} {head cap j : Nat}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

abbrev atBody (m : Memory) (a : Addr) (j : Nat) := IndexFrame.body m a "d15" j none

def atEvents (m : Memory) : Logic.Word := [.adopted ⟨⟨m.blocks.size+5,0⟩,0,""⟩]

private theorem atSum (h : Receiver m a b ringName) (index : Word m b headId head)
    (fits : head + j < 2^64) :
    Eval p Source.atSum (atBody m a j) (.num (head+j : Nat)) (atBody m a j) :=
  Eval.binary (x := head) (y := j)
    (IndexFrame.readWord h (by decide) index _) (IndexFrame.readIndex h.runtime (by decide) _)
    rfl rfl rfl (size_add fits)

private theorem atData (h : Receiver m a b ringName) (data : Data m b base) :
    Eval p (Source.readData "849:16") (atBody m a j) (.ptr base) (atBody m a j) := by
  obtain ⟨f,d,c,g,hf,hd,slot⟩ := data
  have obj : Receiver (atBody m a j) a b ringName := IndexFrame.inside h
  have member : (atBody m a j).member (.loc a) dataId = .ok (.loc d) := by
    simp [Memory.member,obj.recordAt,hf,hd,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have live : Slot (atBody m a j) d c g (.ptr .int) .live (.ptr base) :=
    slot.transport (IndexFrame.prior (a := a) (id := "d15") (n := j) (tag := none)
      (Array.getElem?_eq_some_iff.mp slot.present).choose) obj.runtime
  exact eval_read (Eval.member (Eval.dereference (IndexFrame.readThis h (by decide) "849:16")
    obj.designate) member) live (by intro eq; cases eq)

theorem atOffset (link : Header.Linked library p) (h : Receiver m a b ringName)
    (direct : b.arraySite = none) (index : Word m b headId head)
    (capacity : Word m b capacityId cap) (pos : 0 < cap)
    (fits : head + j < 2^64) (phase : Object.Ordinary k) (space : m.blocks.size + 9 ≤ 2^31) :
    Segment p (.live (.eval Source.atOffset :: k) vs (atBody m a j))
      (.live k (.num (slot cap head j) :: vs) (Method.padded (atBody m a j) 7)) (atEvents m) := by
  let mid := atBody m a j
  have size : mid.blocks.size = m.blocks.size + 2 := by simp [mid,IndexFrame.frame,Memory.enter]
  have obj : Receiver mid a b ringName := IndexFrame.inside h
  have address : Eval p (Source.constAddress "849:24") mid (.ptr a) mid := by
    apply Object.addressOf _ (by simp [Memory.address,obj.element,direct,
      Bind.bind,Except.bind,Pure.pure,Except.pure])
    exact Eval.dereference (Eval.cast (IndexFrame.readThis h (by decide) _) (by decide) rfl)
      obj.designate
  obtain ⟨f,d,c,g,hf,hd,slot⟩ := capacity
  have word : Word mid b capacityId cap :=
    ⟨f,d,c,g,hf,hd,slot.transport (IndexFrame.prior (a := a) (id := "d15") (n := j) (tag := none)
      (Array.getElem?_eq_some_iff.mp slot.present).choose) obj.runtime⟩
  have events : atEvents m = Tag.events (normBody mid a (head+j)) := by
    rw [normalize_events,size]
    rfl
  rw [events]
  exact normalize_expr (m := mid) link obj direct word pos address (atSum h index fits) phase (by omega)

theorem at_value (link : Header.Linked library p) (h : Receiver m a b ringName)
    (direct : b.arraySite = none) (index : Word m b headId head)
    (capacity : Word m b capacityId cap) (pos : 0 < cap)
    (fits : head + j < 2^64) (data : Data m b base) (range : Range m base cap)
    (phase : Object.Ordinary k) (space : m.blocks.size + 9 ≤ 2^31) :
    Segment p (.live (.eval Source.atValue :: k) vs (atBody m a j))
      (.live k (.loc (advance base (slot cap head j)) :: vs) (Method.padded (atBody m a j) 7))
      (atEvents m) := by
  let sub := Source.info "849:16" .int .lvalue
  let mid := atBody m a j
  let out := Method.padded mid 7
  have r : Range out base cap := by
    apply (Changes.holes mid 7 (fun _ => False)).range
    obtain ⟨c,hc,rest⟩ := range.allocated
    exact ⟨range.nz,⟨c,(IndexFrame.prior (a := a) (id := "d15") (n := j) (tag := none)
      (Array.getElem?_eq_some_iff.mp hc).choose).trans hc,rest⟩,IndexFrame.runtime h.runtime⟩
  have valid := slot_bound pos head j
  have compute : binaryOp out .int "[]" (.ptr base) (.num (slot cap head j)) =
      .ok (out,.loc (advance base (slot cap head j))) := by
    simp [binaryOp,show isAssign "[]" = false by rfl,binaryValue,r.offset (Nat.le_of_lt valid),
      range_designate r valid,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine Segment.lead (u := .live (.eval (Source.readData "849:16") :: .eval Source.atOffset ::
    .binary sub "[]" false :: k) vs mid) rfl rfl ?_
  refine (atData h data _ _).trans ?_
  refine (atOffset (k := .binary sub "[]" false :: k) link h direct index capacity pos fits (fun m v => phase m v) space).follow ?_
  refine Segment.one ?_ rfl
  change [applyBinary sub "[]" false k (.num (slot cap head j) :: .ptr base :: vs) out] = _
  simp [applyBinary,operands,sub,Source.info,compute]
  rfl

theorem at_ref (link : Header.Linked library p) (h : Receiver m a b ringName)
    (direct : b.arraySite = none) (index : Word m b headId head)
    (capacity : Word m b capacityId cap) (pos : 0 < cap)
    (fits : head + j < 2^64) (data : Data m b base) (range : Range m base cap)
    (hd : gather order stack = ([.ptr a,.num j],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + 9 ≤ 2^31) :
    Segment p (.live (.invoke i atName order :: k) stack m)
      (.live k (.loc (advance base (slot cap head j)) :: vs) (Method.padded m 9)) (atEvents m) :=
  IndexFrame.invoke_eval (cost := 7) (n := j) rfl (Source.at_def link) h trivial hd phase
    (by omega) (at_value link h direct index capacity pos fits data range (fun m v => phase m v) space)

end Theseus.Library.Ring

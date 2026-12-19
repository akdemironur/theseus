import Theseus.Library.Ring.PopStep

/-! The popper reads the original front cell after rotation. This
includes both permitted orders of evaluating the call arguments. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular

variable {p : Program} {s : Site} {m : Memory} {q : Buffer Int} {b c u f z : Block}
  {i : Info} {k : Code} {vs stack : Stack} {order : List Nat} {x : Int}

namespace Pop

theorem popper_address (r : Layout s m b) (hf : Counts.binding b popperId s.popper)
    (h : Receiver m s.popper f popperName) (direct : f.arraySite = none) :
    let mid := active s q m 10
    Eval p Source.popper mid (.ptr s.popper) mid := by
  intro mid
  obtain ⟨g,found,binding⟩ := hf
  have ring : Receiver mid s.loc b ringName := active_receiver r.receiver
  have popper : Receiver mid s.popper f popperName := active_receiver h
  apply Object.addressOf
  · refine Eval.cast (v := .loc s.popper) ?_ (by decide) rfl
    · apply Eval.member (Eval.dereference (active_this r.receiver _) ring.designate)
      change mid.member (.loc s.loc) popperId = .ok (.loc s.popper)
      simp [Memory.member,ring.recordAt,found,binding,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · simp [Memory.address,popper.element,direct,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem invoke (link : Header.Linked library p)
    (r : Layout s m b) (hf : Counts.binding b popperId s.popper)
    (h : Receiver m s.popper f popperName) (direct : f.arraySite = none)
    (cell : Slot m (head s q) z s.gen .int .live (.num x))
    (phase : Object.Ordinary k) (space : m.blocks.size + 12 ≤ 2^31) :
    To p (.live (.eval Source.popCall :: k) vs (active s q m 10))
      (.live k (.num x :: vs) (active s q m 11)) := by
  let mid := active s q m 10
  have name : mid.lookup "d9" = .ok (.loc (head s q)) := rfl
  refine Arguments.call2 (C := fun t => To p t (.live k (.num x :: vs) (active s q m 11)))
    (fun _ _ step rest => step.trans rest) ?_
    (popper_address r hf h direct) (Eval.var name) ?_
  · exact Segment.next (w := []) (v := []) (fun _ _ => rfl)
  · intro order args hd
    have path := default_pop (i := Source.info "694:16" .int) link
      (active_receiver (s := s) (n := 10) (q := q) h) (active_slot cell) hd phase
      (by rw [active_size]; omega)
    rw [active_padded] at path
    exact path

def exit (k : Code) : Code :=
  .leave :: .endCall popFrontName .int :: k

theorem finish (link : Header.Linked library p)
    (r : Ready s m q b c u) (hf : Counts.binding b popperId s.popper)
    (h : Receiver m s.popper f popperName) (direct : f.arraySite = none)
    (cell : Slot m (head s q) z s.gen .int .live (.num x))
    (phase : Object.Ordinary k) (space : m.blocks.size + 12 ≤ 2^31) :
    let endMem := updated s q m c u
    To p (.live (.exec (.ret (some Source.popCall)) :: exit k) vs (active s q endMem 10))
      (.live k (.num x :: vs) (Method.padded endMem 12)) := by
  intro endMem
  have layout : Layout s endMem b :=
    ⟨⟨after_receiver r r.layout.receiver,r.layout.self,r.layout.used,r.layout.limit⟩,
      r.layout.front,r.layout.data⟩
  have size : endMem.blocks.size = m.blocks.size := by simp [endMem,updated,shifted,put]
  refine To.step (u := .live (.eval Source.popCall :: .jump .ret :: exit k)
    vs (active s q endMem 10)) rfl rfl ?_
  refine (invoke (k := .jump .ret :: exit k) link layout hf (after_receiver r h) direct
    (after_cell r cell) (fun m v => phase m v) (by omega)).trans ?_
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (.num x :: vs)
    (Method.padded (Method.frame ringName s.loc .none endMem) 11)) rfl rfl ?_
  exact Method.leave_padded (arg := .none) rfl 11

end Pop

theorem pop_front (link : Header.Linked library p)
    (r : Ready s m q b c u) (hf : Counts.binding b popperId s.popper)
    (h : Receiver m s.popper f popperName) (direct : f.arraySite = none)
    (cell : Slot m (Pop.head s q) z s.gen .int .live (.num x))
    (bound : q.head < q.capacity) (positive : 0 < q.count)
    (valid : q.count ≤ q.capacity) (limit : q.capacity ≤ 2^32)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + 12 ≤ 2^31) :
    Segment p (.live (.invoke i popFrontName order :: k) stack m)
      (.live k (.num x :: vs) (Method.padded (Pop.updated s q m c u) 12)) (Pop.events m) := by
  let tail := Instr.exec (.ret (some Source.popCall)) :: Pop.exit k
  let body := [Source.assertNonempty "686:9",Source.bindRef,Source.shift,.ret (some Source.popCall)]
  refine (Method.enter (arg := .none) (cls := ringName) (result := .int)
    (code := .seq [.block body]) rfl (Source.popFront_def link) phase r.layout.receiver.runtime
    (by change m.blocks.size + 1 ≤ 2^31; omega) trivial r.layout.receiver.mostDerived
    r.layout.receiver.checkCall r.layout.receiver.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine (Pop.assert_nonempty (k := .exec Source.bindRef :: .exec Source.shift :: tail)
    link r.read positive (fun m v => phase m v) (by omega) "686:9").trans ?_
  refine (Pop.bind_ref (k := .exec Source.shift :: tail) link r.read bound cell
    (fun m v => phase m v) (by omega)).trans ?_
  refine (Pop.advance_head (k := tail) link r bound positive valid limit
    (fun m v => phase m v) (by omega)).follow ?_
  exact Pop.finish link r hf h direct cell phase space

end Theseus.Library.Ring

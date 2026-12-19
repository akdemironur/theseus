import Theseus.Library.Ring.PopEntry

/-! Rotating the ring changes the metadata while preserving the local
reference, its array element and the overlapping popper subobject. -/
namespace Theseus.Library.Ring.Pop
open Logic Logic.Indexed Circular

variable {p : Program} {s : Site} {m : Memory} {q : Buffer Int} {b c u : Block}
  {k : Code} {vs : Stack} {d : Addr} {cls : String} {g n : Nat} {ty : Ty} {v w : Value}

def updated (s : Site) (q : Buffer Int) (m : Memory) (c u : Block) :=
  put (shifted m s.front c q.capacity q.head) s.used u (.num (q.count-1 : Nat))

def events (m : Memory) : Logic.Word := [.adopted ⟨⟨m.blocks.size+7,0⟩,0,""⟩]

theorem active_size : (active s q m n).blocks.size = m.blocks.size + 1 + n := by
  simp [active,withRef,localMemAt,nested,Memory.enter,Method.padded_size,Method.frame_size,Method.Arg.cost]

theorem active_runtime (rt : m.constantFloor = none) : (active s q m n).constantFloor = none := rt

theorem active_receiver (h : Receiver m d b cls) : Receiver (active s q m n) d b cls := by
  have hit : (Method.body ringName s.loc .none m).blocks[d.block]? = some (some b) :=
    (Method.prior (Array.getElem?_eq_some_iff.mp h.present).choose).trans h.present
  exact {h with
    runtime := active_runtime h.runtime
    present := (Object.holes_at (Array.getElem?_eq_some_iff.mp hit).choose n).trans hit}

theorem active_slot (slot : Slot m d b g ty .live v) : Slot (active s q m n) d b g ty .live v :=
  (Method.slot_pad (count := n) (Method.slot (cls := ringName) (a := s.loc)
    (arg := .none) slot)).transport rfl (active_runtime slot.runtime)

theorem active_this (h : Receiver m s.loc b ringName) (site : String) :
    let mid := active s q m n
    Eval p (Source.readVar site "this" (.ptr (.record ringName))) mid (.ptr s.loc) mid := by
  intro mid
  let a : Addr := ⟨m.blocks.size,0⟩
  have name : mid.lookup "this" = .ok (.loc a) := rfl
  have here : Slot (Method.body ringName s.loc .none m) a (Method.self ringName s.loc)
      0 (.ptr (.record ringName)) .live (.ptr s.loc) := by
    have bound := (Array.getElem?_eq_some_iff.mp h.present).choose
    refine ⟨by change m.blocks.size ≠ 0; omega,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,
      Method.runtime h.runtime⟩
    simp [Memory.enter,Method.frame,Method.Arg.attach,a]
  have slot : Slot mid a (Method.self ringName s.loc) 0 (.ptr (.record ringName))
      .live (.ptr s.loc) := (Method.slot_pad (count := n) here).transport rfl (active_runtime h.runtime)
  exact eval_read (Eval.var name) slot (by intro e; cases e)

theorem active_put (slot : Slot m d b g ty .live v) :
    put (active s q m n) d b w = active s q (put m d b w) n :=
  congrArg (withRef (head s q)) (Method.put_inside slot)

theorem active_padded {count : Nat} :
    Method.padded (active s q m n) count = active s q m (n+count) :=
  congrArg (withRef (head s q)) Method.padded_add

theorem after_index (r : Ready s m q b c u) :
    Slot (shifted m s.front c q.capacity q.head) s.used u s.usedGen .ulong .live (.num q.count) :=
  word_separate r.index r.size s.separate _

theorem after_cell (r : Ready s m q b c u) {z : Block} (cell : Slot m d z g .int .live v) :
    Slot (updated s q m c u) d z g .int .live v :=
  word_other (after_index r) (word_other r.index cell (by decide) _) (by decide) _

theorem after_receiver (r : Ready s m q b c u) {z : Block} (h : Receiver m d z cls) :
    Receiver (updated s q m c u) d z cls :=
  (h.afterWord r.index _).afterWord (after_index r) _

theorem advance_head (link : Header.Linked library p)
    (r : Ready s m q b c u) (bound : q.head < q.capacity)
    (positive : 0 < q.count) (valid : q.count ≤ q.capacity) (limit : q.capacity ≤ 2^32)
    (phase : Object.Ordinary k) (space : m.blocks.size + 11 ≤ 2^31) :
    Segment p (.live (.exec Source.shift :: k) vs (active s q m 2))
      (.live k vs (active s q (updated s q m c u) 10)) (events m) := by
  let mid := active s q m 2
  let i := Source.info "689:9" .void
  have h : Receiver mid s.loc b ringName := active_receiver r.layout.receiver
  have cap := word_binding r.layout.limit
    (active_slot (q := q) (s := s) (n := 2) r.cap.choose_spec)
  have size : mid.blocks.size = m.blocks.size + 3 := active_size
  have seen : events m = rotationEvents mid := by rw [rotationEvents,size]; rfl
  rw [seen]
  refine Segment.lead (u := .live (.eval (.call i incrementFrontName [Source.address "689:9"]) ::
    .drop :: k) vs mid) rfl rfl ?_
  refine Arguments.call1.trans ((h.address r.layout.self "689:9"
    (active_this r.layout.receiver _) _ _).trans ?_)
  have path := increment_front (i := i) (order := [0]) (stack := .ptr s.loc :: vs)
    (k := .drop :: k) link h r.layout.self cap r.layout.front (active_slot r.index) bound
    r.layout.used (active_slot r.size) s.separate positive valid (by omega) rfl
    (fun m v => phase m v) (by omega)
  have changed : shifted mid s.front c q.capacity q.head =
      active s q (shifted m s.front c q.capacity q.head) 2 := active_put r.index
  rw [changed,active_put (after_index r),active_padded] at path
  exact path.follow (Segment.one rfl rfl)

end Theseus.Library.Ring.Pop

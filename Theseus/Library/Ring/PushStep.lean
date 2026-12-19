import Theseus.Library.Ring.PushEntry

/-! Branch-local storage in push_back. The check has already retired
one receiver. Growing retires one further receiver. Rotating instead
retires eight slots and records one fresh base adoption. -/
namespace Theseus.Library.Ring.Overload
open Logic Logic.Indexed Circular

def prepCost (q : Buffer Int) := if q.count = q.capacity then 9 else 2

def prepEvents (m : Memory) (q : Buffer Int) : Logic.Word :=
  if q.count = q.capacity then [.adopted ⟨⟨m.blocks.size+6,0⟩,0,""⟩] else []

def selectedName (q : Buffer Int) :=
  if q.count = q.capacity then rotateName else incrementBackName

def actionSite (form : Overload) (q : Buffer Int) :=
  if q.count = q.capacity then form.shift else form.grow

def cost (q : Buffer Int) := prepCost q + 8 + 1

variable {p : Program} {s : Site} {d : Addr} {m : Memory} {q : Buffer Int} {b c u : Block}
  {i : Info} {k : Code} {vs : Stack} {count : Nat}

theorem selected_eq (form : Overload) (q : Buffer Int) :
    form.selected q = mutator (form.actionSite q) (selectedName q) := by
  unfold selected mutator actionSite selectedName
  split <;> rfl

theorem body_size (form : Overload) :
    (form.body s d m count).blocks.size = m.blocks.size+1+count := by
  simp [body,nested,Method.padded_size,Memory.enter,Method.frame_size,arg,Method.Arg.cost]

theorem address_in_block (form : Overload) (r : Readable s m q b) (site : String) :
    let mid := (form.body s d m 1).enter
    Eval p (Source.address site) mid (.ptr s.loc) mid := by
  intro mid
  let a : Addr := ⟨m.blocks.size,0⟩
  have h : Readable s (form.body s d m 1) q b := r.inside
  have name : mid.lookup "this" = .ok (.loc a) := by cases form <;> rfl
  have here : Slot (Method.body ringName s.loc (form.arg d) m) a
      (Method.self ringName s.loc) 0 (.ptr (.record ringName)) .live (.ptr s.loc) := by
    have bound := (Array.getElem?_eq_some_iff.mp r.receiver.present).choose
    refine ⟨by change m.blocks.size ≠ 0; omega,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,
      Method.runtime r.receiver.runtime⟩
    simp [Memory.enter,Method.frame,arg,Method.Arg.attach,a]
  have slot : Slot mid a (Method.self ringName s.loc) 0 (.ptr (.record ringName))
      .live (.ptr s.loc) := (Method.slot_pad (count := 1) here).transport rfl h.receiver.runtime
  exact (Stable.enter.keep h.receiver).address h.direct site
    (eval_read (Eval.var name) slot (by intro e; cases e))

theorem dispatch (form : Overload) (link : Header.Linked library p)
    (r : Ready s m q b c u) (bound : q.head < q.capacity)
    (valid : q.count ≤ q.capacity) (limit : q.capacity ≤ 2^32)
    (phase : Object.Ordinary k) (space : m.blocks.size + cost q ≤ 2^31) :
    Segment p (.live (.invoke i (selectedName q) [0] :: k) (.ptr s.loc :: vs)
        (form.body s d m 1).enter)
      (.live k (.unit :: vs) (form.body s d (edit s m q c u) (prepCost q)).enter)
      (prepEvents m q) := by
  let mid := (form.body s d m 1).enter
  have after : Readable s mid q b := by
    have inside : Readable s (form.body s d m 1) q b := r.read.inside
    exact inside.transport (fun _ _ => rfl) inside.receiver.runtime
  have size : mid.blocks.size = m.blocks.size+2 := form.body_size
  have idx : Slot mid s.front c s.frontGen .ulong .live (.num q.head) :=
    (Method.slot_pad (count := 1) (Method.slot (cls := ringName) (a := s.loc)
      (arg := form.arg d) r.index)).transport rfl after.receiver.runtime
  have used : Slot mid s.used u s.usedGen .ulong .live (.num q.count) :=
    (Method.slot_pad (count := 1) (Method.slot (cls := ringName) (a := s.loc)
      (arg := form.arg d) r.size)).transport rfl after.receiver.runtime
  unfold selectedName edit prepEvents cost prepCost at *
  split
  · rename_i full
    rw [ite_eq_left full] at space
    have change : shifted mid s.front c q.capacity q.head =
        (form.body s d (shifted m s.front c q.capacity q.head) 1).enter :=
      congrArg Memory.enter (Method.put_inside r.index)
    have seen : rotationEvents mid = [.adopted ⟨⟨m.blocks.size+6,0⟩,0,""⟩] := by
      rw [rotationEvents,size]
    have step := rotate (i := i) (order := [0]) (stack := .ptr s.loc :: vs) link
      after.receiver after.direct after.cap r.layout.front idx bound (by omega) rfl phase (by omega)
    rw [change,seen] at step
    exact step
  · rename_i room
    rw [ite_eq_right room] at space
    have change : put mid s.used u (.num (q.count+1 : Nat)) =
        (form.body s d (put m s.used u (.num (q.count+1 : Nat))) 1).enter :=
      congrArg Memory.enter (Method.put_inside r.size)
    have step := increment_back (i := i) (order := [0]) (stack := .ptr s.loc :: vs) link
      after.receiver r.layout.used used (Nat.lt_of_le_of_ne valid room) (by omega)
      rfl phase (by omega)
    rw [change] at step
    exact step

theorem update (form : Overload) (link : Header.Linked library p)
    (r : Ready s m q b c u) (bound : q.head < q.capacity)
    (valid : q.count ≤ q.capacity) (limit : q.capacity ≤ 2^32)
    (phase : Object.Ordinary k) (space : m.blocks.size + cost q ≤ 2^31) :
    Segment p (.live (.exec form.branch :: k) vs (form.body s d m 0))
      (.live k vs (form.body s d (edit s m q c u) (prepCost q))) (prepEvents m q) := by
  refine (form.select link r.read phase (by unfold cost at space; omega)).trans ?_
  rw [selected_eq]
  refine Arguments.block.trans ?_
  let site := form.actionSite q
  let call := Expr.call (Source.info site .void) (selectedName q) [Source.address site]
  refine Segment.lead (u := .live (.eval call :: .drop :: .leave :: k) vs
    (form.body s d m 1).enter) rfl rfl ?_
  refine Arguments.call1.trans ((form.address_in_block r.read site _ _).trans ?_)
  refine (form.dispatch (k := .drop :: .leave :: k) link r bound valid limit
    (fun m v => phase m v) space).follow ?_
  exact To.step rfl rfl (To.leave rfl)

end Theseus.Library.Ring.Overload

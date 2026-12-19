import Theseus.Library.Ring.PushStep

/-! Open method execution for both push_back overloads. The argument
is loaded before obtaining the glvalue to assign through. The
normalizations in the full branch adopt distinct base subobjects. -/
namespace Theseus.Library.Ring.Overload
open Logic Logic.Indexed Circular

def target (s : Site) (q : Buffer Int) := advance s.base (last (prepare q))

def stored (s : Site) (m : Memory) (q : Buffer Int) (c u z : Block) (x : Int) :=
  put (edit s m q c u) (target s q) z (.num x)

def saveEvents (m : Memory) (q : Buffer Int) : Logic.Word :=
  [.adopted ⟨⟨m.blocks.size+1+prepCost q+4,0⟩,0,""⟩]

def events (m : Memory) (q : Buffer Int) : Logic.Word :=
  prepEvents m q ++ saveEvents m q

variable {p : Program} {s : Site} {d : Addr} {m : Memory} {q : Buffer Int} {b c u f z : Block}
  {i : Info} {k : Code} {vs stack : Stack} {order : List Nat} {g : Nat} {x y : Int}

theorem back (form : Overload) (link : Header.Linked library p)
    (r : Ready s m q b c u) (bound : q.head < q.capacity)
    (valid : q.count ≤ q.capacity) (limit : q.capacity ≤ 2^32)
    (phase : Object.Ordinary k) (space : m.blocks.size + cost q ≤ 2^31) :
    let mid := edit s m q c u
    Segment p (.live (.eval (.call i backRefName [Source.address form.dest]) :: k) vs
        (form.body s d mid (prepCost q)))
      (.live k (.loc (target s q) :: vs) (form.body s d mid (prepCost q + 8)))
      (saveEvents m q) := by
  intro mid
  let inside := form.body s d mid (prepCost q)
  have read : Readable s inside (prepare q) b := r.edited.inside
  obtain ⟨pos,nonempty,fits⟩ := prepare_fits bound valid limit
  have size : inside.blocks.size = m.blocks.size + 1 + prepCost q := by
    rw [body_size,show mid.blocks.size = m.blocks.size from edit_size]
  have seen : saveEvents m q = rotationEvents inside := by rw [rotationEvents,size]; rfl
  rw [seen]
  refine Arguments.call1.trans ?_
  refine (read.receiver.address read.direct form.dest
    (r.edited.receiver.selfAt (arg := form.arg d) (n := prepCost q) form.distinct _)
    _ _).trans ?_
  have path := back_ref (i := i) (order := [0]) (stack := .ptr s.loc :: vs) link read.receiver
    read.direct read.index read.size read.cap pos nonempty fits read.data read.range
    rfl phase (by unfold cost at space; omega)
  unfold inside body nested at path
  rw [Method.padded_add] at path
  exact path

theorem save_value (form : Overload) (link : Header.Linked library p)
    (r : Ready s m q b c u) (bound : q.head < q.capacity)
    (valid : q.count ≤ q.capacity) (limit : q.capacity ≤ 2^32)
    (input : Slot m d f g .int .live (.num x))
    (cell : Slot m (target s q) z s.gen .int .live (.num y))
    (phase : Object.Ordinary k) (space : m.blocks.size + cost q ≤ 2^31) :
    Segment p (.live (.exec form.save :: k) vs (form.body s d (edit s m q c u) (prepCost q)))
      (.live k vs (form.body s d (stored s m q c u z x) (prepCost q+8))) (saveEvents m q) := by
  let i := Source.info form.dest .int .lvalue
  let lhs := Expr.call i backRefName [Source.address form.dest]
  let tail := Instr.binary i "=" true :: .drop :: k
  let mid := form.body s d (edit s m q c u) (prepCost q)
  let out := form.body s d (edit s m q c u) (prepCost q+8)
  have live : Slot out (target s q) z s.gen .int .live (.num y) :=
    Method.slot_pad (Method.slot (r.retain cell))
  refine Segment.lead (u := .live (.eval (.binary i "=" lhs form.value) :: .drop :: k)
    vs mid) rfl rfl ?_
  refine Segment.lead (u := .live (.eval form.value :: .eval lhs :: tail) vs mid) rfl rfl ?_
  refine (form.load (s := s) (count := prepCost q) (r.retain input) _ _).trans ?_
  refine (form.back (k := tail) link r bound valid limit (fun m v => phase m v) space).follow ?_
  refine To.step (u := .live (.drop :: k) (.loc (target s q) :: vs)
    (put out (target s q) z (.num x))) ?_ rfl ?_
  · change [applyBinary i "=" true (.drop :: k)
      (.loc (target s q) :: .num x :: vs) out] = _
    have ok : binaryOp out i.ty "=" (.loc (target s q)) (.num x) =
        .ok (put out (target s q) z (.num x),.loc (target s q)) := by
      simp [binaryOp,show isAssign "=" = true by rfl,live.modifiable,live.write,
        Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [applyBinary,operands,ok]
  · unfold out body nested
    rw [Method.put_inside (r.retain cell)]
    exact Segment.one rfl rfl

theorem push (form : Overload) (link : Header.Linked library p)
    (r : Ready s m q b c u) (bound : q.head < q.capacity)
    (valid : q.count ≤ q.capacity) (limit : q.capacity ≤ 2^32)
    (input : Slot m d f g .int .live (.num x))
    (cell : Slot m (target s q) z s.gen .int .live (.num y))
    (hd : gather order stack = ([.ptr s.loc,.loc d],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + cost q ≤ 2^31) :
    Segment p (.live (.invoke i form.name order :: k) stack m)
      (.live k (.unit :: vs) (Method.padded (stored s m q c u z x) (cost q)))
      (events m q) := by
  refine (form.entry (s := s) link r.layout.receiver input hd phase
    (by unfold cost at space; omega)).trans ?_
  refine (form.update (k := .exec form.save :: exitCode form.name .void k) link r
    bound valid limit (fun m v => phase m v) space).trans ?_
  refine (form.save_value (k := exitCode form.name .void k) link r bound valid limit input cell
    (fun m v => phase m v) space).follow ?_
  exact finishPaddedAction (arg := form.arg d) rfl (by cases form <;> decide)

theorem full_cost (h : q.count = q.capacity) :
    cost q = 18 ∧ events m q =
      [.adopted ⟨⟨m.blocks.size+6,0⟩,0,""⟩,.adopted ⟨⟨m.blocks.size+14,0⟩,0,""⟩] := by
  simp [cost,prepCost,events,prepEvents,saveEvents,h]

theorem spare_cost (h : q.count < q.capacity) :
    cost q = 11 ∧ events m q = [.adopted ⟨⟨m.blocks.size+7,0⟩,0,""⟩] := by
  simp [cost,prepCost,events,prepEvents,saveEvents,Nat.ne_of_lt h]

end Theseus.Library.Ring.Overload

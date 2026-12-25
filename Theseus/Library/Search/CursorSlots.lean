import Theseus.Library.Search.Bindings
import Theseus.Library.Search.Cleanup
import Theseus.Logic.Changes

/-! Storage and lifetime of a cursor pair. Both locators point into
the same window. Releasing the right object must leave the left live. -/
namespace Theseus.Library.Search.Objects
open Logic Logic.Indexed Logic.Iter

variable {d : Template} {w : Window d} {n : Names} {m : Memory} {i j count : Nat}
  {p : Program} {δ : Symbols} {k : Code} {vs : Stack}

def left (w : Window d) (n : Names) (m : Memory) : Frame :=
  ⟨m.blocks,{},(params w n m).scopes,n.it⟩

def right (w : Window d) (n : Names) (m : Memory) (i : Nat) : Frame :=
  ⟨((left w n m).after d (w.owner.addr i)).blocks,
    ((left w n m).site d).scheduled,(params w n m).scopes,n.stop⟩

def active (w : Window d) (n : Names) (m : Memory) (i : Nat) :=
  (right w n m i).after d (w.owner.addr w.last)

abbrev localAt (w : Window d) (n : Names) (m : Memory) (i count : Nat) :=
  Method.padded (active w n m i) count

theorem size : (active w n m i).blocks.size = m.blocks.size + 4 := by
  simp [active,right,left,Frame.after]

theorem prior (lt : j < m.blocks.size) : (active w n m i).blocks[j]? = m.blocks[j]? := by
  slot_lookup [active,right,left,Frame.after]

theorem runtime (rt : m.constantFloor = none) : (active w n m i).constantFloor = none := rt

theorem bound (fresh : n.Fresh) : Bound w n (active w n m i) := fresh.pair rfl

theorem lhs (inputs : Inputs w m) :
    let f := left w n m
    CursorAt (localAt w n m i count) d f.cursor (w.pos i)
      ((f.shape d).header .live) (f.ptrValue d (w.owner.addr i)) := by
  let f := left w n m
  have nz : f.bs.size ≠ 0 := by
    change m.blocks.size ≠ 0
    have := inputs.data.bound; omega
  have h := Frame.cursorAt (f := f) (pos := w.pos i) nz inputs.data.runtime w.scalar w.capacity
  apply CursorAt.pad
  refine h.transport ?_ inputs.data.runtime
  intro j lt
  change j < (right w n m i).bs.size at lt
  change ((right w n m i).bs.push _ |>.push _)[j]? = (right w n m i).bs[j]?
  slot_lookup []

theorem rhs (inputs : Inputs w m) :
    let f := right w n m i
    CursorAt (localAt w n m i count) d f.cursor (w.pos w.last)
      ((f.shape d).header .live) (f.ptrValue d (w.owner.addr w.last)) := by
  apply CursorAt.pad
  exact Frame.cursorAt (f := right w n m i) (pos := w.pos w.last)
    (by simp [right,left,Frame.after]) inputs.data.runtime w.scalar w.capacity

def scope (n : Names) (j : Nat) : Scope :=
  { names := [(n.stop,⟨j+2,0⟩),(n.it,⟨j,0⟩)],owned := [j+2,j]
    exits := [("",.loc ⟨j+2,0⟩),("",.loc ⟨j,0⟩)] }

theorem scopes : (localAt w n m i count).scopes =
    scope n m.blocks.size :: (params w n m).scopes := by
  have apart (a : Nat) :
      (Value.loc ⟨a,0⟩ != Value.loc ⟨a+1+1,0⟩) = true := by
    change (!(a == a+1+1 && true)) = true
    simp; omega
  simp [localAt,Method.padded,active,right,left,Frame.after,Frame.site,LocalAggregate.Site.scheduled,
    LocalAggregate.Site.named,LocalAggregate.Site.loc,Memory.schedule,scope,apart]

theorem actions (inputs : Inputs w m) :
    (localAt w n m i count).actions =
      [("",.loc (right w n m i).cursor.loc),("",.loc (left w n m).cursor.loc)] := by
  have a := (lhs (n := n) (i := i) (count := count) inputs).object.present
  have b := (rhs (n := n) (i := i) (count := count) inputs).object.present
  have same : ∀ d : Addr, (Value.loc d == Value.loc d) = true := by
    intro d
    change (d.block == d.block && d.index == d.index) = true
    simp
  simp only [Frame.cursor,left,right,Frame.after,Array.size_push] at a b
  simp only [Memory.actions,scopes,scope]
  simp [a,b,OneField.Site.header,Memory.interleaveExits,
    show (Phase.live != Phase.ended) = true by rfl,same]
  exact ⟨by simp [right,left,Frame.cursor,Frame.after],rfl⟩

private theorem inactive {q : Memory} (dead : q.blocks[j]? = some none) :
    Method.release q j = q := by
  cases h : q.blocks.size <;> simp [Method.release,Memory.expire,h,Memory.retire,dead]

theorem pop :
    (Memory.mk (Object.holes m.blocks (count+2+2)) (localAt w n m i count).scopes).leave =
      Method.padded (params w n m) (4+count) := by
  rw [scopes]
  let out := Method.padded (params w n m) (count+2+2)
  have changes := Changes.holes (params w n m) (count+2+2) (fun _ => False)
  have expired : ∀ j, m.blocks.size ≤ j → j < m.blocks.size+4+count →
      out.blocks[j]? = some none := by
    intro j lo hi
    refine changes.retired j lo ?_
    change j < (Object.holes m.blocks (count+2+2)).size
    rw [Object.holes_size]; omega
  change Method.release (Method.release out (m.blocks.size+2)) m.blocks.size = _
  rw [inactive (expired _ (by omega) (by omega)),inactive (expired _ (by omega) (by omega))]
  unfold out
  rw [show count+2+2 = 4+count by omega]

theorem leave (inputs : Inputs w m) :
    To p (.live (.leave :: k) vs (localAt w n m i count))
      (.live k vs (Method.padded (params w n m) (4+count))) := by
  let cur := localAt w n m i count
  let f := left w n m
  let g := right w n m i
  have nz : f.bs.size ≠ 0 := by change m.blocks.size ≠ 0; have := inputs.data.bound; omega
  refine To.step (u := .live (.destroy "" (.loc g.cursor.loc) ::
    .destroy "" (.loc f.cursor.loc) :: .expire :: k) vs cur) ?_ rfl ?_
  · change [State.live (cleanupCode cur ++ k) vs cur] = _
    rw [cleanupCode,actions inputs]
    rfl
  refine (Frame.cleanup (f := g) (d := d) (count := count) (scopes := cur.scopes)
    (a := w.owner.addr w.last) (by simp [g,right,left,Frame.after])).trans ?_
  refine (Frame.cleanup (f := f) (d := d) (count := count+2) (scopes := cur.scopes)
    (a := w.owner.addr i) nz).trans ?_
  rw [← pop (i := i)]
  exact Segment.one rfl rfl

variable {d : Template} {w : Window d} {m : Memory} {n : Names} {i count : Nat}

theorem name (fresh : n.Fresh) :
    (localAt w n m i count).lookup n.it = .ok (.loc (left w n m).cursor.loc) := by
  obtain ⟨_,_,_,_,_,ne⟩ := fresh.facts
  simp [Memory.lookup,scopes,scope,List.lookup,beq_eq_false_iff_ne.mpr ne]
  rfl

theorem stop :
    (localAt w n m i count).lookup n.stop = .ok (.loc (right w n m i).cursor.loc) := by
  simp [Memory.lookup,scopes,scope,List.lookup,right,left,Frame.cursor,Frame.after]
  rfl

theorem updated (inputs : Inputs w m) :
    put (localAt w n m i count) (left w n m).cursor.field ((left w n m).ptrValue d (w.owner.addr i))
      (.ptr (w.owner.addr (i+1))) = localAt w n m (i+1) count := by
  have slot := (lhs (n := n) (i := i) (count := 0) inputs).pointer
  unfold localAt
  rw [Method.put_pad (m := active w n m i) slot]
  simp (disch := omega) [put,active,right,left,Frame.after,Frame.cursor,Frame.site,
    Frame.shape,Frame.ptrValue,OneField.member,LocalAggregate.Site.scheduled,
    LocalAggregate.Site.named,LocalAggregate.Site.loc,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

theorem span (inputs : Inputs w m) (le : i ≤ w.last) :
    Span (localAt w n m i count) (w.pos i) (w.pos w.last) :=
  let live := (inputs.transport (out := active w n m i) (fun _ lt => prior lt)
    inputs.data.runtime).data
  (live.transport (out := localAt w n m i count) (Object.holes_at live.bound count)
    inputs.data.runtime).span le w.bounds.2

end Theseus.Library.Search.Objects

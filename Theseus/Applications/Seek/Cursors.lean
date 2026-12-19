import Theseus.Applications.Seek.Pointers
import Theseus.Library.Search.Cleanup
import Theseus.Logic.Changes

/-! The two automatic cursor objects and their independent lifetimes. -/
namespace Theseus.Applications.Seek.Objects
open Library Library.Search
open Logic Logic.Indexed

variable [labels : Labels]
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

omit labels in
theorem size : (active w n m i).blocks.size = m.blocks.size + 4 := by
  simp [active,right,left,Frame.after]

omit labels in
theorem prior (lt : j < m.blocks.size) : (active w n m i).blocks[j]? = m.blocks[j]? := by
  simp only [active,right,left,Frame.after,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

omit labels in
theorem runtime (rt : m.constantFloor = none) : (active w n m i).constantFloor = none := rt

omit labels in
theorem bound (fresh : n.Fresh) : Bound w n (active w n m i) := pair fresh rfl

private theorem declare {f : Frame} {i h : Info} {a : Addr} {e : Expr} {tag : String}
    (checked : MatchesAt p d δ) (layout : Layout d) (nz : f.bs.size ≠ 0)
    (room : f.bs.size + 2 ≤ 2^31) (ty : i.ty = d.cursorTy)
    (arg : Eval p (.cast h tag e) (f.started d) (.ptr a) (f.started d)) :
    Exec p (Source.declare f.id d.cursorTy (.aggregate i .braces [.cast h tag e]))
      (f.site d).before (f.after d a) :=
  PointerAggregate.Frame.declare (p := p) (f := f.generic) (d := Frame.model d)
    checked.cursor (Frame.facts layout) nz room ty arg

theorem first (checked : MatchesAt p d δ) (layout : Layout d)
    (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 4 ≤ 2^31) :
    Exec p (Marked.init d n .object) (params w n m).enter
      ((left w n m).after d (w.owner.addr w.first)) := by
  let mid := (left w n m).started d
  have nz : m.blocks.size ≠ 0 := by have := inputs.data.bound; omega
  have cur : Inputs w mid := by
    refine inputs.transport ?_ inputs.data.runtime
    intro j lt
    simp only [mid,left,Frame.started,Frame.stage,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have names : Bound w n mid := single fresh rfl
  exact declare (f := left w n m) checked layout nz
    (by change m.blocks.size + 2 ≤ _; omega) rfl (names.first cur _ _)

theorem second (checked : MatchesAt p d δ) (layout : Layout d)
    (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 4 ≤ 2^31) :
    Exec p (Marked.finish d n .object) ((left w n m).after d (w.owner.addr w.first))
      (active w n m w.first) := by
  let f := right w n m w.first
  let mid := f.started d
  have sz : f.bs.size = m.blocks.size+2 := by simp [f,right,left,Frame.after]
  have cur : Inputs w mid := by
    refine inputs.transport ?_ inputs.data.runtime
    intro j lt
    simp only [mid,f,right,left,Frame.started,Frame.stage,Frame.after,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have names : Bound w n mid := pair fresh rfl
  exact declare (f := f) checked layout (by omega) (by omega) rfl (names.last cur _ _)

theorem start (checked : MatchesAt p d δ) (layout : Layout d)
    (fresh : n.Fresh) (inputs : Inputs w m) (space : m.blocks.size + 4 ≤ 2^31) :
    To p (.live (entry d n .object k) vs (params w n m).enter)
      (.live (testCode d n .object ++ tail d n .object k) vs (active w n m w.first)) :=
  (first checked layout fresh inputs space _ _).trans
    ((second checked layout fresh inputs space _ _).trans (Segment.one rfl rfl))

omit labels in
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
  simp only [Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

omit labels in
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

omit labels in
theorem scopes : (localAt w n m i count).scopes =
    scope n m.blocks.size :: (params w n m).scopes := by
  have apart (a : Nat) :
      (Value.loc ⟨a,0⟩ != Value.loc ⟨a+1+1,0⟩) = true := by
    change (!(a == a+1+1 && true)) = true
    simp; omega
  simp [localAt,Method.padded,active,right,left,Frame.after,Frame.site,LocalAggregate.Site.scheduled,
    LocalAggregate.Site.named,LocalAggregate.Site.loc,Memory.schedule,scope,apart]

omit labels in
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

omit labels in
private theorem inactive {q : Memory} (dead : q.blocks[j]? = some none) :
    Method.release q j = q := by
  cases h : q.blocks.size <;> simp [Method.release,Memory.expire,h,Memory.retire,dead]

omit labels in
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

omit labels in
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

end Theseus.Applications.Seek.Objects

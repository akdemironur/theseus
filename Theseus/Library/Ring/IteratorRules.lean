import Theseus.Library.Ring.IteratorEquality
import Theseus.Library.Ring.Representation

/-! Iterator access derives a temporary cell loan at the wrapped
physical index. Moving the iterator transfers its two field tickets
and leaves every ring ticket untouched. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

def Positioned (it : IteratorSite) (m : Memory) :=
  ∃ b, Receiver m it.loc b iteratorName ∧ b.arraySite = none ∧
    Counts.binding b indexId it.index ∧ Counts.binding b parentId it.parent

def position (it : IteratorSite) (γ : GName) (a : Addr) (j : Nat) := iprop(
  cell γ it.index it.indexGen .ulong .live (.num j) ∗
  cell γ it.parent it.parentGen (.ptr (.record ringName)) .live (.ptr a))

variable {it other : IteratorSite} {p : Program} {m out : Memory} {γ : GName} {a : Addr}
  {j t n l : Nat} {s : Site} {q : Buffer Int} {x : Int} {xs : List Int} {W : Nat → Prop}

theorem Positioned.address (h : Positioned it m) : m.address (.loc it.loc) = .ok (.ptr it.loc) := by
  obtain ⟨b,r,direct,_⟩ := h
  simp [Memory.address,r.element,direct,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Positioned.stable (h : Positioned it m) (change : Changes m out l W) :
    Positioned it out := by
  obtain ⟨b,r,direct,fields⟩ := h
  obtain ⟨cells,hb⟩ := change.shape _ _ r.present
  exact ⟨{b with cells},{r with present := hb,runtime := change.runtime r.runtime},direct,fields⟩

def iterator : IteratorView := ⟨Positioned,position,Positioned.address,Positioned.stable⟩

theorem Positioned.read (h : Positioned it m) :
    heap γ m ∗ position it γ a j ⊢ ⌜∃ b c, Cursor it m a j b c⌝ := by
  obtain ⟨b,r,direct,index,parent⟩ := h
  unfold position
  iintro ⟨H,J,A⟩
  ihave %pos := Indexed.agreement $$ [$H $J]
  ihave %target := Indexed.agreement $$ [$H $A]
  obtain ⟨c,slot⟩ := pos
  ipureintro
  exact ⟨b,c,r,direct,index,parent,slot,target⟩

theorem lend (rep : Represents q n xs) (access : xs[j]? = some x) :
    ownBuffer s γ q ⊢ concrete.loan s n γ xs (advance s.base (slot q.capacity q.head j)) x := by
  obtain ⟨valid,_⟩ := List.getElem?_eq_some_iff.mp access
  have found : q.cells[slot q.capacity q.head j]? = some x := by
    rw [rep.capacity,rep.atIndex j valid,access]
  have same : q.cells.set (slot q.capacity q.head j) x = q.cells := by
    obtain ⟨bound,hx⟩ := List.getElem?_eq_some_iff.mp found
    rw [← hx,List.set_getElem_self bound]
  dsimp only [View.loan,concrete,representation,ownBuffer]
  iintro ⟨A,B,C⟩
  ihave ⟨T,K⟩ := slice.focus found $$ B
  iframe T
  iintro T
  ihave B := K $$ %x T
  rw [same]
  iexists q
  iframe A B C
  ipureintro
  exact rep

theorem deref_spec (link : Header.Linked library p) : Dereference p concrete iterator := by
  intro s n xs it j x γ m k vs live active access phase space i order stack hd
  change Live s n m at live
  change Positioned it m at active
  simp only [show iterator.own = position from rfl]
  refine expose (xs := xs) live ?_
  intro q r f u rep ready
  apply Rule.inspect (φ := ∃ b c, Cursor it m s.loc j b c)
  · iintro ⟨H,-,I⟩
    iapply active.read $$ [$H $I]
  rintro ⟨b,c,h⟩
  have valid := (List.getElem?_eq_some_iff.mp access).choose
  have path := deref (i := i) link h ready.read (rep.capacity.symm ▸ rep.head)
    (by rw [rep.count,rep.capacity]; exact rep.bound) (rep.capacity.symm ▸ live.capacity.2)
    (rep.count.symm ▸ valid) hd phase space
  let d := advance s.base (slot q.capacity q.head j)
  have change : Changes m (Method.padded m 10) 10 (fun _ => False) := Changes.holes _ _ _
  refine Rule.lift (exit := .value (.loc d)) (out := Method.padded m 10) path ?_
  iintro ⟨H,B,I⟩
  imodintro
  isplitl [H]
  · iapply heap_padded h.receiver.runtime 10 $$ H
  iexists d
  iframe I
  isplitr
  · ipureintro
    exact ⟨rfl,rfl,live.stable change,active.stable change,change,slot q.capacity q.head j,
      by rw [rep.capacity]; exact slot_bound rep.positive _ _,rfl⟩
  iapply lend rep access $$ B

theorem move_spec (link : Header.Linked library p) (dir : Direction) :
    Move p concrete iterator dir := by
  intro s n xs it j γ m k vs live active allow phase space i order stack hd
  change Live s n m at live
  change Positioned it m at active
  simp only [show iterator.own = position from rfl]
  refine expose (xs := xs) live ?_
  intro q r f u rep ready
  apply Rule.inspect (φ := ∃ b c, Cursor it m s.loc j b c)
  · iintro ⟨H,-,I⟩
    iapply active.read $$ [$H $I]
  rintro ⟨b,c,h⟩
  have path := h.move (i := i) link allow (Nat.le_trans rep.bound live.capacity.2) hd phase space
  let out := Method.padded (Cursor.updated m it c (dir.next j)) 1
  have change : Changes m out 1 (· = it.index.block) :=
    (Changes.write (W := (· = it.index.block)) h.position (.num (dir.next j)) rfl).trans (Changes.holes _ 1 _)
  refine Rule.lift (exit := .value (.loc it.loc)) (out := out) path ?_
  dsimp only [position,concrete,representation]
  iintro ⟨H,B,J,A⟩
  imod Indexed.write (w := .num (dir.next j)) h.position trivial $$ [$H $J] with ⟨H,J⟩
  imodintro
  isplitl [H]
  · unfold out Cursor.updated
    iapply heap_padded _ 1 $$ H
    exact h.receiver.runtime
  iframe J A
  isplitr
  · ipureintro
    exact ⟨rfl,rfl,live.stable change,active.stable change,change⟩
  iexists q
  iframe B
  ipureintro
  exact rep

theorem compare_spec (link : Header.Linked library p) (cmp : Comparison) :
    Compare p concrete iterator cmp := by
  intro s n it other j t γ m k vs live left right phase space i order stack hd
  change Live s n m at live
  change Positioned it m at left
  change Positioned other m at right
  simp only [show iterator.own = position from rfl]
  apply Rule.inspect (φ := ∃ b c, Cursor it m s.loc j b c)
  · iintro ⟨H,I,-⟩
    iapply left.read $$ [$H $I]
  rintro ⟨b,c,h⟩
  apply Rule.inspect (φ := ∃ r u, Cursor other m s.loc t r u)
  · iintro ⟨H,-,I⟩
    iapply right.read $$ [$H $I]
  rintro ⟨r,u,otherCursor⟩
  have path : To p (.live (.invoke i cmp.name order :: k) stack m)
      (.live k (cmp.answer j t :: vs) (Method.padded m cmp.cost)) := by
    cases cmp with
    | unequal => exact h.unequal link otherCursor hd phase space
    | equal =>
      have eq : ((j : Int) == (t : Int)) = (j == t) := by
        rw [Bool.eq_iff_iff]
        simp only [beq_iff_eq]
        omega
      simpa only [eq] using! h.equal (i := i) link otherCursor hd phase space
  have change : Changes m (Method.padded m cmp.cost) cmp.cost (fun _ => False) :=
    Changes.holes _ _ _
  refine Rule.lift (exit := .value (cmp.answer j t)) (out := Method.padded m cmp.cost) path ?_
  iintro ⟨H,I,T⟩
  imodintro
  isplitl [H]
  · iapply heap_padded h.receiver.runtime cmp.cost $$ H
  iframe I T
  ipureintro
  exact ⟨rfl,rfl,live.stable change,left.stable change,right.stable change,change⟩

theorem iteratorOps (link : Header.Linked library p) : IteratorOps p concrete iterator :=
  ⟨deref_spec link,move_spec link,compare_spec link⟩


/-- A live cursor cannot satisfy a second parent or position at the
same machine state. The same check applies across storage generations. -/
theorem Cursor.unique {b c r u : Block} {a' : Addr}
    (one : Cursor it m a j b c) (two : Cursor it m a' t r u) : a = a' ∧ j = t := by
  obtain ⟨_,x⟩ := one.target
  obtain ⟨_,y⟩ := two.target
  have same := (x.load (by intro h; cases h)).symm.trans (y.load (by intro h; cases h))
  have pos := (one.position.load (by intro h; cases h)).symm.trans
    (two.position.load (by intro h; cases h))
  cases same
  exact ⟨rfl,by cases pos; rfl⟩

theorem no_past_access (xs : List Int) (x : Int) :
    xs[xs.length]? ≠ some x ∧ ¬ Direction.forward.allowed xs.length xs.length ∧
    ¬ Direction.backward.allowed 0 xs.length := by
  simp [Direction.allowed]

end Theseus.Library.Ring

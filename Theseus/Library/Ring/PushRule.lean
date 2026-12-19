import Theseus.Library.Ring.Representation
import Theseus.Library.Ring.Push

/-! Public overwrite rules for both selected push_back overloads.
A disjoint argument cell and every independent frame survive. The
view hides the current head, the overwritten slot and unused values. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular Iris Iris.BI

def pushCost (n : Nat) (xs : List Int) := if xs.length = n then 18 else 11

def pushEvents (m : Memory) (n : Nat) (xs : List Int) : Logic.Word :=
  if xs.length = n then
    [.adopted ⟨⟨m.blocks.size+6,0⟩,0,""⟩,.adopted ⟨⟨m.blocks.size+14,0⟩,0,""⟩]
  else [.adopted ⟨⟨m.blocks.size+7,0⟩,0,""⟩]

def pushWrites (s : Site) (n : Nat) (xs : List Int) (j : Nat) : Prop :=
  j = s.base.block ∨ j = if xs.length = n then s.front.block else s.used.block

def View.afterPush (V : View) (s : Site) (n : Nat) (γ : GName) (xs : List Int)
    (d : Addr) (g : Nat) (x : Int) (m : Memory) : Ensures :=
  fun e out ev => iprop(⌜e = .value .unit ∧ ev = pushEvents m n xs ∧ V.live s n out ∧
    Changes m out (pushCost n xs) (pushWrites s n xs)⌝ ∗
      V.own s n γ (Model.window n xs x) ∗ integer γ d g x)

def Push (p : Program) (V : View) (form : Overload) : Prop :=
  ∀ s n xs d g x γ m k vs, V.live s n m → s.outside d → Object.Ordinary k →
    m.blocks.size + pushCost n xs ≤ 2^31 →
    Invocation γ p form.name [.ptr s.loc,.loc d] m iprop(V.own s n γ xs ∗ integer γ d g x)
      k vs (V.afterPush s n γ xs d g x m)

local bi (IProp CppGF)
variable {s : Site} {p : Program} {m : Memory} {q : Buffer Int} {γ : GName} {n g : Nat}
  {xs : List Int} {x y : Int} {d : Addr} {b c u z : Block}

theorem push_bounds (rep : Represents q n xs) :
    last (prepare q) < q.cells.length := by
  rw [rep.extent]
  have capacity : (prepare q).capacity = n := by unfold prepare; split <;> exact rep.capacity
  unfold last
  rw [capacity]
  exact slot_bound rep.positive _ _

theorem push_budget (m : Memory) (rep : Represents q n xs) :
    Overload.cost q = pushCost n xs ∧ Overload.events m q = pushEvents m n xs := by
  unfold pushCost pushEvents
  by_cases eq : xs.length = n
  · rw [ite_eq_left eq,ite_eq_left eq]
    exact Overload.full_cost (by rw [rep.count,eq,rep.capacity])
  · rw [ite_eq_right eq,ite_eq_right eq]
    exact Overload.spare_cost (by rw [rep.count,rep.capacity]; exact Nat.lt_of_le_of_ne rep.bound eq)

theorem push_changes (rep : Represents q n xs) (r : Ready s m q b c u)
    (target : Slot m (Overload.target s q) z s.gen .int .live (.num y)) (x : Int) :
    Changes m (Method.padded (Overload.stored s m q c u z x) (Overload.cost q))
      (pushCost n xs) (pushWrites s n xs) := by
  have first : Changes m (edit s m q c u) 0 (pushWrites s n xs) := by
    unfold edit
    split
    · rename_i full
      apply Changes.write r.index
      right
      rw [rep.count,rep.capacity] at full
      rw [ite_eq_left full]
    · rename_i room
      apply Changes.write r.size
      right
      rw [rep.count,rep.capacity] at room
      rw [ite_eq_right room]
  have second := Changes.write (W := pushWrites s n xs) (r.retain target) (.num x) (.inl rfl)
  rw [(push_budget m rep).1]
  simpa only [Nat.zero_add,Method.padded,Overload.stored] using
    (first.trans second).trans (Changes.holes _ (pushCost n xs) _)

theorem edit_update (r : Ready s m q b c u) :
    heap γ m ∗ fields s γ q ⊢ |==> (heap γ (edit s m q c u) ∗ fields s γ (prepare q)) := by
  unfold edit prepare
  split
  · simp only [fields,Indices.own,shifted]
    iintro ⟨H,D,F,U⟩
    imod Indexed.write (w := .num (slot q.capacity q.head 1)) r.index trivial $$
      [$H $F] with ⟨H,F⟩
    imodintro
    iframe
  · simp only [fields,Indices.own,Counts.own]
    iintro ⟨H,D,F,U,L⟩
    imod Indexed.write (w := .num (q.count+1 : Nat)) r.size trivial $$ [$H $U] with ⟨H,U⟩
    imodintro
    iframe

theorem push_update (r : Ready s m q b c u)
    (read : q.cells[last (prepare q)]? = some y)
    (target : Slot m (Overload.target s q) z s.gen .int .live (.num y)) (x : Int) :
    heap γ m ∗ ownBuffer s γ q ⊢ |==>
      (heap γ (Method.padded (Overload.stored s m q c u z x) (Overload.cost q)) ∗
        ownBuffer s γ (Model.push q x)) := by
  have set := slice.update (γ := γ) (a := s.base) read (r.retain target) x
  rw [prepare_target]
  unfold ownBuffer
  iintro ⟨H,F,A,S⟩
  imod edit_update r $$ [$H $F] with ⟨H,F⟩
  imod set $$ [$H $A] with ⟨H,A⟩
  imodintro
  unfold fields Overload.stored Overload.target
  iframe A S
  isplitl [H]
  · iapply heap_padded _ (Overload.cost q) $$ H
    exact (r.retain target).runtime
  iexact F

theorem push_spec (form : Overload) (link : Header.Linked library p) : Push p concrete form := by
  intro s n xs d g x γ m k vs live _ phase space i order stack hd
  change Live s n m at live
  refine expose (xs := xs) live ?_
  intro q b c u rep r
  let y := q.cells[last (prepare q)]'(push_bounds rep)
  have read : q.cells[last (prepare q)]? = some y := List.getElem?_eq_getElem (push_bounds rep)
  apply Rule.inspect (φ := (∃ f, Slot m d f g .int .live (.num x)) ∧
    (∃ z, Slot m (Overload.target s q) z s.gen .int .live (.num y)))
  · unfold ownBuffer
    iintro ⟨H,⟨-,A,-⟩,I⟩
    ihave %input := Indexed.agreement $$ [$H $I]
    ihave %cell := slice.lookup read $$ [$H $A]
    ipureintro
    exact ⟨input,cell⟩
  rintro ⟨⟨f,input⟩,⟨z,cell⟩⟩
  have change := push_changes rep r cell x
  have result := Model.push_refines rep x
  obtain ⟨budget,word⟩ := push_budget m rep
  have path := form.push (i := i) link r (rep.capacity.symm ▸ rep.head)
    (by rw [rep.count,rep.capacity]; exact rep.bound) (rep.capacity.symm ▸ live.capacity.2)
    input cell hd phase (by rw [budget]; exact space)
  refine Rule.lift (exit := .value .unit)
    (out := Method.padded (Overload.stored s m q c u z x) (Overload.cost q)) path ?_
  dsimp only [View.afterPush,concrete,representation]
  iintro ⟨H,A,I⟩
  imod push_update r read cell x $$ [$H $A] with ⟨H,A⟩
  imodintro
  iframe H I
  isplitr
  · ipureintro
    exact ⟨rfl,word,live.stable change,change⟩
  iexists Model.push q x
  iframe A
  ipureintro
  exact result

end Theseus.Library.Ring

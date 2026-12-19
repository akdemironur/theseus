import DynamicHeap

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method

/-- Both paths replace one bank and preserve the other one. -/
inductive Bank where
  | lo
  | hi

def Bank.address (b : Bank) (s : Item) := match b with
  | .lo => s.root+1
  | .hi => s.root+2

def Bank.offset : Bank → Nat
  | .lo => 0
  | .hi => 8

def Bank.node (b : Bank) (z : Model) := match b with
  | .lo => z.1
  | .hi => z.2

def Bank.accepts (b : Bank) (x : Int) : Prop := match b with
  | .lo => 0 < x ∧ x ≤ 49
  | .hi => 49 < x

def Bank.replace (b : Bank) (z : Model) (fresh : Node) : Model := match b with
  | .lo => (some fresh, z.2)
  | .hi => (z.1, some fresh)

def moved (m : Memory) (s : Item) (b : Bank) (x : Int) : Item :=
  {s with model := b.replace s.model (m.blocks.size+3,x)}
def released (m : Memory) (s : Item) (b : Bank) := dropped m (ref (b.node s.model))
def writeNew (m : Memory) (s : Item) (b : Bank) :=
  put (released m s b) (loc (b.address s)) (member s.root b.offset (b.node s.model))
    (.ptr (loc (m.blocks.size+3)))
def advance (m : Memory) (s : Item) (b : Bank) (x : Int) :=
  Fresh.pushed (padded (writeNew m s b) 3) x

variable {m : Memory} {s : Item} {b : Bank} {x : Int} {j : Nat}

theorem write_size : (writeNew m s b).blocks.size = m.blocks.size := by
  simp [writeNew,put,released,dropped_size]

theorem advanced_size : (advance m s b x).blocks.size = m.blocks.size+4 := by
  simp [advance,Fresh.pushed,Library.Dynamic.install,
    show ∀ m, (padded m 3).blocks.size = m.blocks.size+3 from fun m => Object.holes_size m.blocks 3,write_size]

theorem advanced_small (lt : j < m.blocks.size+3) :
    (advance m s b x).blocks[j]? = (padded (writeNew m s b) 3).blocks[j]? := by
  simp [advance,Fresh.pushed,Library.Dynamic.install,Array.getElem?_push,
    show ∀ m, (padded m 3).blocks.size = m.blocks.size+3 from fun m => Object.holes_size m.blocks 3,
    write_size,Nat.ne_of_lt lt]

theorem advanced_fresh :
    (advance m s b x).blocks[m.blocks.size+3]? = some (some (Fresh.scalar x)) := by
  simp only [advance,Fresh.pushed,Library.Dynamic.install,Array.getElem?_push,
    show ∀ m, (padded m 3).blocks.size = m.blocks.size+3 from fun m => Object.holes_size m.blocks 3,
    write_size,↓reduceIte]

theorem advanced_before (lt : j < m.blocks.size) :
    (advance m s b x).blocks[j]? = (writeNew m s b).blocks[j]? :=
  (advanced_small (by omega)).trans (Object.holes_at (by rwa [write_size]) 3)

theorem advancedOff (lt : j < m.blocks.size) (other : j ≠ b.address s) :
    (advance m s b x).blocks[j]? = (released m s b).blocks[j]? :=
  (advanced_before (s := s) (b := b) (x := x) lt).trans (Array.getElem?_setIfInBounds_ne other.symm)

theorem idle (lt : j < m.blocks.size) (outside : ¬ owns s j) :
    (advance m s b x).blocks[j]? = m.blocks[j]? := by
  simp only [owns,not_or] at outside
  cases b with
  | lo => exact (advancedOff (s := s) (b := .lo) lt outside.2.1).trans (dropped_other _ outside.2.2.2.1)
  | hi => exact (advancedOff (s := s) (b := .hi) lt outside.2.2.1).trans (dropped_other _ outside.2.2.2.2)

theorem Live.retain (h : Live m s) (small : j ≤ s.root+2) :
    (released m s b).blocks[j]? = m.blocks[j]? := by
  cases b with
  | lo => exact dropped_other _ (fun eq => Nat.not_le.mpr (h.lower.data eq).1 small)
  | hi => exact dropped_other _ (fun eq => Nat.not_le.mpr (h.upper.data eq).1 small)

theorem Live.movedForm (h : Live m s) (fits : Fits x) (band : b.accepts x) :
    legal (moved m s b x).model := by
  have left : ∀ j, ref s.model.1 = some j → j < m.blocks.size :=
    fun j eq => h.lt (.inr (.inr (.inr (.inl eq))))
  have right : ∀ j, ref s.model.2 = some j → j < m.blocks.size :=
    fun j eq => h.lt (.inr (.inr (.inr (.inr eq))))
  have form := h.form
  change legal (b.replace s.model (m.blocks.size+3,x))
  generalize s.model = z at left right form ⊢
  cases b <;> rcases z with ⟨_|⟨i,y⟩,_|⟨j,w⟩⟩ <;>
    simp [legal,ref,Bank.replace,Bank.accepts,fits] at left right form band ⊢ <;> grind

end Transfer.Dynamic

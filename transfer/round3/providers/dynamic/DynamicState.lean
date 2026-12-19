import Library
import DynamicModel
import LagIncoming

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Iris

def layout := cpp_select% (Framework.layout library shape.name)
def constructor := cpp_select% (definition library shape.ctor)
def mutator := cpp_select% (definition library mark.name)
def test := cpp_select% (definition library covered.name)
def destructor := cpp_select% (definition library shape.dtor)
def leftName := layout.record.fields.head!.id
def rightName := layout.record.fields.getLast!.id
def argName := mutator.fn.params.getLast!.id

abbrev Item := Class.Object Model
abbrev Hold := Option Node

def loc (j : Nat) : Addr := ⟨j,0⟩
def ref (q : Hold) := q.map Prod.fst
def value (q : Hold) := Value.ptr (baseAddress (ref q))
def header (s : Item) (phase : Phase) : Block :=
  {storage := .auto, size := 1, ty := some (.record shape.name), fill := .uninit, cells := ∅
   localDecl := some s.id, phase, recordBytes := 16, fields :=
     [⟨leftName,false,some (loc (s.root+1)),0⟩,⟨rightName,false,some (loc (s.root+2)),8⟩]}
def member (r off : Nat) (q : Hold) := OneField.member r off (.ptr .int) (value q)

def Saved (m : Memory) (r : Nat) (q : Hold) :=
  ∀ j y, q = some (j,y) → r + 2 < j ∧ m.blocks[j]? = some (some (Fresh.scalar y))

structure Live (m : Memory) (s : Item) : Prop where
  zero : m.blocks[0]? = some none
  rt : m.constantFloor = none
  nz : s.root ≠ 0
  form : legal s.model
  root : m.blocks[s.root]? = some (some (header s .live))
  left : m.blocks[s.root+1]? = some (some (member s.root 0 s.model.1))
  right : m.blocks[s.root+2]? = some (some (member s.root 8 s.model.2))
  lower : Saved m s.root s.model.1
  upper : Saved m s.root s.model.2

def owns (s : Item) (j : Nat) :=
  j = s.root ∨ j = s.root+1 ∨ j = s.root+2 ∨ ref s.model.1 = some j ∨ ref s.model.2 = some j

variable {s : Item} {m out : Memory} {r j : Nat} {q : Hold}

theorem owned : j ∈ shape.owned s ↔ owns s j := by
  change j ∈ s.root :: ([s.root+1,s.root+2] ++ (ref s.model.1).toList ++ (ref s.model.2).toList) ↔ _
  simp [owns]

theorem Saved.keep (h : Saved m r q)
    (same : ∀ j, ref q = some j → out.blocks[j]? = m.blocks[j]?) : Saved out r q := by
  rintro j y rfl
  exact ⟨(h j y rfl).1,(same j rfl).trans (h j y rfl).2⟩

theorem Saved.data (h : Saved m r q) (eq : ref q = some j) :
    r+2 < j ∧ ∃ x, m.blocks[j]? = some (some (Fresh.scalar x)) := by
  rcases q with _|⟨i,y⟩
  · contradiction
  change some i = some j at eq
  cases eq
  exact ⟨(h j y rfl).1, y, (h j y rfl).2⟩

theorem Saved.ok (h : Saved m r q) : Disposable m false .int 1 (ref q) := by
  intro i eq
  obtain ⟨lt,y,present⟩ := h.data eq
  exact ⟨_,⟨by omega,present,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem Live.keep (h : Live m s) (same : ∀ j, owns s j → out.blocks[j]? = m.blocks[j]?)
    (z : out.blocks[0]? = some none) (rt : out.constantFloor = none) : Live out s :=
  ⟨z,rt,h.nz,h.form,(same _ (.inl rfl)).trans h.root,(same _ (.inr (.inl rfl))).trans h.left,
    (same _ (.inr (.inr (.inl rfl)))).trans h.right,h.lower.keep (fun _ a => same _ (.inr (.inr (.inr (.inl a))))),
    h.upper.keep (fun _ a => same _ (.inr (.inr (.inr (.inr a)))))⟩

theorem Live.present (h : Live m s) (mem : owns s j) : ∃ b, m.blocks[j]? = some (some b) ∧ b.size = 1 := by
  rcases mem with rfl|rfl|rfl|lower|upper
  · exact ⟨_,h.root,rfl⟩
  · exact ⟨_,h.left,rfl⟩
  · exact ⟨_,h.right,rfl⟩
  · obtain ⟨_,x,pres⟩ := h.lower.data lower
    exact ⟨_,pres,rfl⟩
  · obtain ⟨_,x,pres⟩ := h.upper.data upper
    exact ⟨_,pres,rfl⟩

theorem Live.lt (h : Live m s) (mem : owns s j) : j < m.blocks.size := by
  obtain ⟨_,pres,_⟩ := h.present mem
  exact (Array.getElem?_eq_some_iff.mp pres).choose

theorem Live.zeroFree (h : Live m s) : ¬owns s 0 := by
  intro own
  obtain ⟨_,pres,_⟩ := h.present own
  rw [h.zero] at pres
  cases pres

theorem Live.different (h : Live m s) (lower : ref s.model.1 = some j) :
    ref s.model.2 ≠ some j := by
  have form := h.form
  generalize s.model = z at lower form ⊢
  rcases z with ⟨_|⟨l,x⟩,_|⟨k,y⟩⟩ <;> simp [ref,legal] at form lower ⊢
  omega

def Left (m : Memory) (s : Item) (ph : Phase) :=
  MemberSlot m (loc s.root) (loc (s.root+1)) shape.name leftName (header s ph)
    (member s.root 0 s.model.1) 0 (.ptr .int) (value s.model.1)
def Right (m : Memory) (s : Item) (ph : Phase) :=
  MemberSlot m (loc s.root) (loc (s.root+2)) shape.name rightName (header s ph)
    (member s.root 8 s.model.2) 0 (.ptr .int) (value s.model.2)

theorem Live.first (h : Live m s) : Left m s .live :=
  ⟨⟨h.nz,h.root,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,h.rt⟩,
   ⟨⟨leftName,false,some (loc (s.root+1)),0⟩,rfl,rfl⟩,
   ⟨Nat.succ_ne_zero _,h.left,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,h.rt⟩⟩

theorem Live.last (h : Live m s) : Right m s .live :=
  ⟨⟨h.nz,h.root,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,h.rt⟩,
   ⟨⟨rightName,false,some (loc (s.root+2)),8⟩,rfl,rfl⟩,
   ⟨Nat.succ_ne_zero _,h.right,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,h.rt⟩⟩

end Transfer.Dynamic

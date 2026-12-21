import Queue
import Theseus.Framework.Structural

/-! Generate the record support, four owned fields and circular borrow
from one description. The borrowed block is a dependency even when
the model sequence is empty. Its owner stays with the caller. -/
noncomputable section
namespace Theseus.Tests.QueueDescription
open Framework.Structural Logic Logic.Indexed Library Library.Queue Library.Circular Iris Iris.BI
open Framework.Wrapped (walk spare)
local bi (IProp CppGF)

def field (s : Site) (f : Field) : Description (Buffer Int) :=
  Description.field (f.addr s).block 0 f.ty .live (fun b => ∃ v, b = f.block s v) (f.value s)

def record (s : Site) : Description (Buffer Int) := fun q =>
  .require (s.base.block < s.root)
    (.product (.block s.root (· = s.header) (fun γ => owner γ s.root .auto ty 1))
      (.product (field s .data q) (.product (field s .capacity q)
        (.product (field s .head q) (field s .count q)))))

def borrowed (s : Site) (g n : Nat) (xs : List Int) : Description (Buffer Int) := fun q =>
  .require (s.base.block ≠ 0 ∧ n ≤ 2^30)
    (.block s.base.block (fun b => b.ty = some .int ∧ b.elements = none ∧ s.base.index+n ≤ b.size)
      (fun γ => iprop(walk γ s.base g n q.head xs ∗
        walk γ s.base g n (slot n q.head xs.length) (spare q))))

def body (s : Site) (g n : Nat) (xs : List Int) : Description (Buffer Int) := fun q =>
  (record s q).product (borrowed s g n xs q)

variable {s : Site} {g n j : Nat} {xs : List Int} {q : Buffer Int} {m out : Memory}
  {p : Program} {γ : GName} {f : Field}

theorem fieldLayout : (field s f q).Valid m ↔
    ∃ v, m.blocks[(f.addr s).block]? = some (some (f.block s v)) := by
  constructor
  · rintro ⟨b,hb,⟨v,rfl⟩,_⟩
    exact ⟨v,hb⟩
  · rintro ⟨v,hv⟩
    exact ⟨_,hv,⟨v,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem layout : (record s q).Valid m ↔ Layout m s := by
  constructor
  · rintro ⟨borrowed,⟨_,hdr,rfl⟩,⟨data,⟨cap,⟨head,count,_⟩,_⟩,_⟩,_⟩
    refine ⟨borrowed,hdr,?_⟩
    intro f
    cases f
    · exact fieldLayout.mp data
    · exact fieldLayout.mp cap
    · exact fieldLayout.mp head
    · exact fieldLayout.mp count
  · intro l
    have all (f : Field) : (field s f q).Valid m := fieldLayout.mpr (l.members f)
    refine ⟨l.borrowed,⟨_,l.header,rfl⟩,⟨all .data,⟨all .capacity,⟨all .head,all .count,?_⟩,?_⟩,?_⟩,?_⟩
    all_goals
      simp [Framework.Structural.Shape.Apart,Framework.Structural.Shape.support,field,
        Description.field,Field.addr,Field.number]

theorem support : j ∈ (record s q).support ↔ s.ownsBlock j := by
  change j ∈ [s.root,s.root+1,s.root+2,s.root+3,s.root+4] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false,Site.ownsBlock]
  omega

theorem whole :
    j ∈ (body s g n xs q).support ↔ s.ownsBlock j ∨ j = s.base.block := by
  rw [body,Framework.Structural.Shape.support,List.mem_append,support]
  exact _root_.or_congr_right List.mem_singleton

theorem live :
    ((body s g n xs q).Valid m ∧ m.constantFloor = none) ↔ Live s n m := by
  constructor
  · rintro ⟨⟨recOk,⟨⟨nz,limit⟩,range⟩,_⟩,rt⟩
    exact ⟨layout.mp recOk,⟨nz,range,rt⟩,limit⟩
  · intro h
    refine ⟨⟨layout.mpr h.layout,⟨⟨h.range.nz,h.limit⟩,h.range.allocated⟩,?_⟩,h.range.runtime⟩
    intro k mem bad
    have le := (support.mp mem).1
    have eq : k = s.base.block := List.mem_singleton.mp bad
    have lt := h.layout.borrowed
    omega

theorem preserve (ok : Live s n m)
    (same : ∀ j, s.ownsBlock j ∨ j = s.base.block → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Live s n out := by
  have h := (live (g := 0) (xs := []) (q := Buffer.borrow [] n)).mpr ok
  exact (live (g := 0) (xs := []) (q := Buffer.borrow [] n)).mp ⟨h.1.preserve (fun j hj => same j (whole.mp hj)),rt⟩

theorem packed :
    (record s q).issued γ = iprop(fields γ s q ∗ storage γ s) := by
  apply BIBase.BiEntails.to_eq
  simp only [record,field,Description.field,Framework.Structural.Shape.issued,fields,storage,
    fieldOwn,memberOwn,Field.addr]
  constructor
  · iintro ⟨R,⟨D,A⟩,⟨C,B⟩,⟨H,I⟩,T,V⟩; iframe
  · iintro ⟨⟨A,B,I,V⟩,R,D,C,H,T⟩; iframe

def projected (s : Site) (g n : Nat) (γ : GName) (xs : List Int) := iprop(
  ∃ q : Buffer Int, ⌜Represents q n xs⌝ ∗ (body s g n xs q).issued γ)

theorem agrees : projected = representation := by
  rw [← Framework.Wrapped.representation_eq]
  funext s g n γ xs
  apply BIBase.BiEntails.to_eq
  simp only [projected,body,borrowed,Framework.Structural.Shape.issued,packed,
    Framework.Wrapped.representation]
  constructor
  · iintro ⟨%q,%h,⟨F,S⟩,W⟩
    iexists q
    iframe F W S
    ipureintro
    exact h
  · iintro ⟨%q,%h,F,W,S⟩
    iexists q
    iframe F S W
    ipureintro
    exact h

def generated : Queue.View := {concrete with own := projected, preserve := preserve}

theorem generatedEq : generated = concrete := by
  rw [generated,agrees]
  rfl

theorem checked (link : Header.Linked library p) : CertifiedSpec p generated := by
  rw [generatedEq]
  exact certified link

theorem callerA : VerifiedMain clientA (· = 0) (fun _ => False) :=
  ClientA.caller rfl (checked linkA).sequential

theorem callerB : VerifiedMain clientB (· = 20) (fun _ => False) :=
  ClientB.caller rfl (checked linkB).sequential

#print axioms fieldLayout
#print axioms layout
#print axioms support
#print axioms whole
#print axioms live
#print axioms preserve
#print axioms packed
#print axioms agrees
#print axioms generatedEq
#print axioms checked
#print axioms callerA
#print axioms callerB

end Theseus.Tests.QueueDescription

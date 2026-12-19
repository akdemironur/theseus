import Theseus.Logic.CounterAPI
import Theseus.Logic.Programs

/-! Concrete implementation of the abstract single-object view. Neither
the address, the generation, nor any unrelated block is fixed. -/
noncomputable section
namespace Theseus.Logic.Counter
open Object Iris Iris.BI
local bi (IProp CppGF)

def ty := Ty.record "Counter"
def ctor := "_ZN7CounterC1Ei"
def addr (j : Nat) : Addr := ⟨j,0⟩

def owner (id : String) (value gen : Nat) : Block :=
  { storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅
    localDecl := some id, generation := gen, recordBytes := 4
    fields := [⟨"d1",false,some (addr value),0⟩] }

def member (root gen : Nat) (n : Int) : Block :=
  { storage := .member, size := 1, ty := some .int, fill := .uninit
    position := some (root,0), generation := gen
    cells := (∅ : _root_.Std.TreeMap Nat Value).insert 0 (.num n) }

structure Site where
  bs : StorageMap
  id : String
  root : Nat
  value : Nat
  gen : Nat
  accessible : ∃ b, bs[root]? = some (some b) ∧ 0 < b.size ∧
    b.phase = .live ∧ b.arraySite = none
  bound : value < bs.size
  valid : root ≠ 0
  nonnull : value ≠ 0
  apart : value ≠ root

namespace Site
variable (c : Site) (n : Int) (d : Nat) (sc : List Scope)

def image : StorageMap :=
  c.bs.setIfInBounds c.value (some (member c.root c.gen n))

theorem size : (c.image n).size = c.bs.size := by simp [image]

/-- This exact class, field binding and generation are required by the
representation. Addressability alone is enough to form a reference. -/
def Header : Prop := c.bs[c.root]? = some (some (owner c.id c.value c.gen))

theorem root_bound : c.root < c.bs.size := by
  obtain ⟨_,present,_⟩ := c.accessible
  exact (Array.getElem?_eq_some_iff.mp present).choose

theorem root_preserved : (holes (c.image n) d)[c.root]? = c.bs[c.root]? := by
  rw [holes_at (by rw [size]; exact c.root_bound)]
  simp [image,c.apart]

theorem root_present (header : c.Header) :
    (holes (c.image n) d)[c.root]? = some (some (owner c.id c.value c.gen)) :=
  (c.root_preserved n d).trans header

theorem member_present :
    (holes (c.image n) d)[c.value]? = some (some (member c.root c.gen n)) := by
  rw [holes_at (by rw [size]; exact c.bound)]
  simp [image,c.bound]

theorem element (header : c.Header) :
    (Memory.mk (holes (c.image n) d) sc).element (addr c.root) =
      .ok (owner c.id c.value c.gen) := by
  simp [Memory.element, Memory.storageAt, addr, c.valid, c.root_present n d header, owner]

end Site

/-- The layout invariant is a fact about the concrete store underlying
this view. The field permission is exclusive, including its generation. -/
def CounterRep (γ : GName) (c : Site) (n : Int) : Assertion := iprop(
  ⌜c.Header⌝ ∗
  point γ (addr c.value) c.gen n)

namespace Site
variable (c : Site) (n : Int) (d : Nat) (sc : List Scope)

def view : View where
  loc := addr c.root
  own γ := CounterRep γ c
  image := c.image
  slots := c.bs.size
  size := c.size
  valid n := by
    obtain ⟨b,present,size,live,plain⟩ := c.accessible
    refine ⟨b,?_,live,plain⟩
    have same : (c.image n)[c.root]? = c.bs[c.root]? := c.root_preserved n 0
    simp [Memory.element,Memory.storageAt,addr,c.valid,same,present,size]

abbrev mem := c.view.mem n d sc

theorem live (runtime : Runtime sc) :
    HasInt (c.mem n d sc) (addr c.value) (member c.root c.gen n) n :=
  ⟨c.nonnull,rfl,c.member_present n d,rfl,rfl,rfl,rfl,rfl,runtime⟩

theorem mem_size : (c.mem n d sc).blocks.size = c.bs.size + d := by
  change (holes (c.image n) d).size = _
  rw [holes_size, size]

theorem update (z : Int) :
    putInt (c.mem n d sc) (addr c.value) (member c.root c.gen n) z = c.mem z d sc := by
  have replace : (holes (c.image n) d).setIfInBounds c.value (some (member c.root c.gen z)) =
      holes (c.image z) d := by
    induction d with
    | zero => simp [holes,image]
    | succ d ih =>
      have lt : c.value < (holes (c.image n) d).size := by
        rw [holes_size,size]
        have := c.bound
        omega
      have lt' : c.value < ((holes (c.image n) d).push none).size := by
        rw [Array.size_push]
        omega
      simp only [holes,Array.setIfInBounds,lt,lt',Array.set_push,↓reduceDIte] at ih ⊢
      rw [ih]
  exact congrArg (fun bs => Memory.mk bs sc) replace

theorem update_resources (γ : GName) (runtime : Runtime sc) (z : Int) :
    world γ (c.mem n d sc) ∗ CounterRep γ c n ⊢ |==>
      (world γ (c.mem z (d+1) sc) ∗ CounterRep γ c z) := by
  have act : world γ (c.mem n d sc) ∗ point γ (addr c.value) c.gen n ⊢ |==>
      (world γ (c.mem z d sc) ∗ point γ (addr c.value) c.gen z) := by
    rw [← c.update n d sc z]
    exact write_point (c.live n d sc runtime) z
  have push : world γ (c.mem z d sc) ⊢ world γ (c.mem z (d+1) sc) := by
    apply world_transfer
    intro j b y ok
    refine ok.transport ?_ runtime
    have lt : j < (c.mem z d sc).blocks.size := ok.bound
    change ((c.mem z d sc).blocks.push none)[j]? = _
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)]
  unfold CounterRep
  iintro ⟨W,%header,X⟩
  imod act $$ [$W $X] with ⟨W,X⟩
  ihave W := push $$ W
  imodintro
  iframe
  ipureintro
  exact header

end Site

theorem representation (γ : GName) (c : Site) (n : Int) (d : Nat) (sc : List Scope) :
    let m := c.mem n d sc
    world γ m ∗ CounterRep γ c n ⊢
      ⌜m.blocks[c.root]? = some (some (owner c.id c.value c.gen)) ∧
       m.member (.loc (addr c.root)) "d1" = .ok (.loc (addr c.value)) ∧
       HasInt m (addr c.value) (member c.root c.gen n) n ∧
       m.load (.loc (addr c.value)) = .ok (.num n)⌝ := by
  intro m
  unfold CounterRep
  iintro ⟨W,%header,X⟩
  ihave %ok := agreement γ m (addr c.value) c.gen n $$ [$W $X]
  ipureintro
  obtain ⟨b,has,gen⟩ := ok
  have actual : b = member c.root c.gen n :=
    Option.some.inj (Option.some.inj (has.present.symm.trans (c.member_present n d)))
  subst b
  refine ⟨c.root_present n d header,?_,has,has.load⟩
  have elem : m.element (addr c.root) = .ok (owner c.id c.value c.gen) := c.element n d sc header
  simp only [Memory.member, Memory.recordAt,elem,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

/-- A framed object need not be the active method receiver. Its location
is interpreted by the same live header and the issued integer permission,
independently of any blocks outside this footprint. -/
theorem access {γ : GName} {c : Site} {n : Int} {m : Memory}
    (unchanged : m.blocks[c.root]? = c.bs[c.root]?) :
    world γ m ∗ CounterRep γ c n ⊢
      ⌜m.member (.loc (addr c.root)) "d1" = .ok (.loc (addr c.value)) ∧
        m.load (.loc (addr c.value)) = .ok (.num n) ∧
        ∃ b, HasInt m (addr c.value) b n ∧ b.generation = c.gen⌝ := by
  unfold CounterRep
  iintro ⟨W,%header,X⟩
  ihave %ok := agreement γ m (addr c.value) c.gen n $$ [$W $X]
  ipureintro
  obtain ⟨b,has,gen⟩ := ok
  refine ⟨?_,has.load,b,has,gen⟩
  have elem : m.element (addr c.root) = .ok (owner c.id c.value c.gen) := by
    have present := unchanged.trans header
    simp [Memory.element, Memory.storageAt,addr,c.valid,present,owner]
  simp only [Memory.member, Memory.recordAt,elem,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

/-- A second permission at the same field is impossible even with a
different logical value. -/
theorem CounterRep.exclusive (γ : GName) (c : Site) (n z : Int) :
    CounterRep γ c n ∗ CounterRep γ c z ⊢ False := by
  unfold CounterRep
  iintro ⟨⟨-,X⟩,-,Y⟩
  iapply Logic.exclusive γ (addr c.value) c.gen c.gen n z $$ [$X $Y]

end Theseus.Logic.Counter

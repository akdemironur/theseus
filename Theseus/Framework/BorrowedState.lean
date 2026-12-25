import Theseus.Framework.Borrowed

noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

inductive Asset (α : Type) where
  | data (slot : Nat) (cells : List Int)
  | object (inst : Instance) (x : α)

variable {α : Type} {F : Family α} {api : Protocol α} {p : Program} {m out : Memory}
  {s : Scope} {n j i k cost : Nat} {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName}
  {a b : Asset α} {ds rest : List (Asset α)} {xs ys : List Int} {ss : List Stmt}
  {id name loc : String} {answer z : Int}

/-- A proof of disjointness covers private blocks and the entire backing
    allocation. A method's write set is always checked against the frame. -/
def Asset.slot : Asset α → Nat
  | .data j _ => j
  | .object r _ => r.root

def Asset.contains (width : Nat) (j : Nat) : Asset α → Prop
  | .data i _ => j = i
  | .object r _ => r.owns width j

def Token (F : Family α) (γ : GName) : Asset α → Assertion
  | .data j xs => iprop(owner γ j .auto .int xs.length ∗ slice γ (atSlot j) 0 xs)
  | .object r x => iprop(F.own r γ x ∗ owner γ r.base .auto .int r.size)

def Wallet (F : Family α) (γ : GName) : List (Asset α) → Assertion
  | [] => iprop(emp)
  | a::ds => iprop(Token F γ a ∗ Wallet F γ ds)

structure Plain (m : Memory) (j n : Nat) : Prop where
  nz : j ≠ 0
  block : ∃ b, m.blocks[j]? = some (some b) ∧ Library.ScalarExit.Simple b ∧
    b.size = n ∧ b.arraySite = none

def Supports (F : Family α) (m : Memory) : Asset α → Prop
  | .data j xs => Plain m j xs.length
  | .object r _ => F.live r m ∧ Plain m r.base r.size

structure Context (F : Family α) (m : Memory) (s : Scope) (n : Nat) (ds : List (Asset α)) : Prop where
  scopes : m.scopes = [s,{}]
  runtime : m.constantFloor = none
  size : m.blocks.size = n
  positive : n ≠ 0
  valid : ∀ u ∈ ds, Supports F m u
  cover : ∀ i b, m.blocks[i]? = some (some b) → ∃ u ∈ ds, u.contains F.width i

theorem Plain.transport (h : Plain m j n) (same : out.blocks[j]? = m.blocks[j]?) :
    Plain out j n := by
  obtain ⟨b,hb,rest⟩ := h.block
  exact ⟨h.nz,b,same.trans hb,rest⟩

theorem Plain.after (h : Plain m j n) (ch : Changes m out cost W) :
    Plain out j n := by
  obtain ⟨b,hb,rest⟩ := h.block
  obtain ⟨_,pres⟩ := ch.shape _ _ hb
  exact ⟨h.nz,_,pres,rest⟩

theorem Plain.range (h : Plain m j n) (rt : m.constantFloor = none) :
    Range m (atSlot j) n := by
  obtain ⟨b,hb,simple,sz,_⟩ := h.block
  exact ⟨h.nz,⟨b,hb,simple.2.1,simple.1.2.2.1,by simp [atSlot,sz]⟩,rt⟩

theorem Plain.bound (h : Plain m j n) : j < m.blocks.size := by
  obtain ⟨_,hb,_⟩ := h.block
  exact (Array.getElem?_eq_some_iff.mp hb).choose

theorem Supports.transport (h : Supports F m a) (rt : out.constantFloor = none)
    (same : ∀ j, a.contains F.width j → out.blocks[j]? = m.blocks[j]?) :
    Supports F out a := by
  cases a with
  | data _ _ => exact Plain.transport h (same _ rfl)
  | object r x =>
    obtain ⟨live,hb⟩ := h
    exact ⟨F.preserve live same rt,hb.transport (same _ (Or.inr rfl))⟩

theorem Supports.bound (h : Supports F m a) (inSlot : a.contains F.width j) :
    j < m.blocks.size := by
  cases a with
  | data i xs => exact (show j = i from inSlot).symm ▸ Plain.bound h
  | object r x =>
    obtain ⟨live,hb⟩ := h
    rcases inSlot with inRoot | rfl
    · exact Nat.lt_of_le_of_lt inRoot.2 (F.bound live)
    exact hb.bound

theorem Supports.extend (h : Supports F m a) (rt : out.constantFloor = none)
    (prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) :
    Supports F out a :=
  h.transport rt (fun j hj => prior j (h.bound hj))

theorem Context.perm (h : Context F m s n ds) (swap : ds.Perm rest) :
    Context F m s n rest := by
  refine ⟨h.scopes,h.runtime,h.size,h.positive,fun a ha => h.valid _ (swap.mem_iff.mpr ha),?_⟩
  intro i b hb
  obtain ⟨u,hu,addr⟩ := h.cover i b hb
  exact ⟨u,swap.mem_iff.mp hu,addr⟩

theorem Wallet.perm (swap : ds.Perm rest) : Wallet F γ ds ⊢ Wallet F γ rest := by
  induction swap with
  | nil => exact .rfl
  | cons u _ ih => exact sep_mono_right ih
  | swap a b ds => simp only [Wallet]; iintro ⟨A,B,F⟩; iframe
  | trans _ _ a b => exact BIBase.Entails.trans a b

/-- Search the ownership list by the physical result of lexical lookup.
    Each success includes a proof of the remainder under permutation. -/
inductive Select : Nat → List (Asset α) → Asset α → List (Asset α) → Prop where
  | first {a : Asset α} {ds} : Select a.slot (a::ds) a ds
  | later {a b : Asset α} {j ds rest} : Select j ds a rest → Select j (b::ds) a (b::rest)

theorem Select.perm (sel : Select j ds a rest) : ds.Perm (a::rest) := by
  induction sel with
  | first => exact .refl _
  | later _ ih => exact (List.Perm.cons _ ih).trans (.swap _ _ _)

theorem Select.get (sel : Select j ds a rest) :
    Wallet F γ ds ⊢ Token F γ a ∗ Wallet F γ rest := Wallet.perm sel.perm

def Apart (width : Nat) (a b : Asset α) :=
  ∀ i, a.contains width i → ¬ b.contains width i

inductive Separate (width : Nat) (head : Asset α) : List (Asset α) → Prop where
  | nil : Separate width head []
  | cons {u us} : Apart width head u → Separate width head us → Separate width head (u::us)

theorem Separate.use (sep : Separate F.width a ds) (mem : b ∈ ds) : Apart F.width a b := by
  induction sep with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact h
    exact ih tail

theorem Context.after (h : Context F m s n ds) (change : Changes m out cost W)
    (now : ∀ u ∈ rest, Supports F out u)
    (keep : ∀ u ∈ ds, ∀ j, u.contains F.width j → ∃ v ∈ rest, v.contains F.width j) :
    Context F out s (n+cost) rest := by
  refine ⟨change.scopes.trans h.scopes,change.runtime h.runtime,by rw [change.size,h.size],
    by have := h.positive; omega,now,?_⟩
  intro j b hb
  have lt := (Array.getElem?_eq_some_iff.mp hb).choose
  by_cases old : j < m.blocks.size
  · have seen : m.blocks[j]? = some m.blocks[j] := Array.getElem?_eq_some_iff.mpr ⟨old,rfl⟩
    cases eq : m.blocks[j] with
    | none => rw [eq] at seen; rw [change.dead _ seen] at hb; cases hb
    | some c =>
      rw [eq] at seen
      obtain ⟨u,mem,slot⟩ := h.cover j c seen
      exact keep u mem j slot
  rw [change.retired _ (Nat.le_of_not_gt old) lt] at hb
  cases hb

theorem Context.call (h : Context F m s n (.object r x::ds))
    (change : Changes m out cost W) (live : F.live r out) (writes : ∀ i, W i → r.owns F.width i)
    (sep : Separate F.width (.object r x) ds) :
    Context F out s (n+cost) (.object r y::ds) := by
  obtain ⟨_,base⟩ := h.valid _ (.head _)
  refine h.after change ?_ ?_
  · intro u mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨live,base.after change⟩
    have known := h.valid u (.tail _ tail)
    exact known.transport (change.runtime h.runtime) (fun i hi =>
      change.same i (known.bound hi) (fun w => sep.use tail i (writes i w) hi))
  · intro u mem i hi
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,.head _,hi⟩
    exact ⟨u,.tail _ tail,hi⟩

theorem Context.output (h : Context F m s n (.object r x::.data j [z]::ds))
    (change : Changes m out cost W) (live : F.live r out)
    (writes : ∀ i, W i → r.owns F.width i ∨ i = j)
    (sep : Separate F.width (.object r x) ds) (apart : Separate F.width (.data j [z]) ds) :
    Context F out s (n+cost) (.object r y::.data j [answer]::ds) := by
  obtain ⟨_,base⟩ := h.valid _ (.head _)
  refine h.after change ?_ ?_
  · intro u mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨live,base.after change⟩
    rcases List.mem_cons.mp tail with rfl | tail
    · exact Plain.after (h.valid _ (.tail _ (.head _))) change
    have known := h.valid u (.tail _ (.tail _ tail))
    refine known.transport (change.runtime h.runtime) (fun i hi =>
      change.same i (known.bound hi) (fun w => ?_))
    rcases writes i w with inside | eq
    · exact sep.use tail i inside hi
    exact apart.use tail i eq hi
  · intro u mem i hi
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,.head _,hi⟩
    rcases List.mem_cons.mp tail with rfl | tail
    · exact ⟨_,.tail _ (.head _),hi⟩
    exact ⟨u,.tail _ (.tail _ tail),hi⟩

theorem Context.dead (h : Context F m s n (.object r x::ds))
    (gone : Gone F m out r) (size : xs.length = r.size) (older : r.base < r.root)
    (sep : Separate F.width (.object r x) ds) :
    Context F out s n (.data r.base xs::ds) := by
  have rt : out.constantFloor = none := by
    simpa [Memory.constantFloor,gone.scopes] using h.runtime
  obtain ⟨_,base⟩ := h.valid _ (.head _)
  refine ⟨gone.scopes.trans h.scopes,rt,gone.size.trans h.size,h.positive,?_,?_⟩
  · intro u mem
    rcases List.mem_cons.mp mem with rfl | tail
    · change Plain out r.base xs.length
      rw [size]
      exact base.transport (gone.prior _ (fun hi => Nat.not_le_of_lt older hi.1))
    exact (h.valid _ (.tail _ tail)).transport rt (fun i hi =>
      gone.prior i (fun inside => sep.use tail i (Or.inl inside) hi))
  · intro j b hb
    have away : ¬ r.inside F.width j := by
      intro inObj
      rw [gone.retired _ inObj] at hb
      cases hb
    obtain ⟨u,mem,slot⟩ := h.cover _ _ ((gone.prior _ away).symm.trans hb)
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,.head _,Or.resolve_left slot away⟩
    exact ⟨u,.tail _ tail,slot⟩

abbrev clear := Library.Dynamic.released

theorem Context.remove (h : Context F m s n (.data j xs::ds))
    (sep : Separate F.width (.data j xs) ds) :
    Context F (clear m j) s n ds := by
  obtain ⟨_,_,hb,_⟩ := (show Plain m j xs.length from h.valid _ (.head _))
  refine ⟨h.scopes,h.runtime,by simp [clear,Library.Dynamic.released,h.size],h.positive,?_,?_⟩
  · intro u mem
    exact (h.valid _ (.tail _ mem)).transport h.runtime (fun i hi =>
      Library.Dynamic.released_other m (fun eq => sep.use mem i eq hi))
  · intro i b hi
    have diff : i ≠ j := by
      rintro rfl
      rw [show (clear m i).blocks[i]? = some none from Library.Dynamic.released_at hb] at hi
      cases hi
    obtain ⟨u,mem,slot⟩ := h.cover _ _ ((Library.Dynamic.released_other m diff).symm.trans hi)
    rcases List.mem_cons.mp mem with rfl | tail
    · exact (diff slot).elim
    exact ⟨u,tail,slot⟩

end Theseus.Framework.Borrowed

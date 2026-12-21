import Theseus.Logic.BatchAgreement
import Theseus.Logic.Transfer

/-! Finite, exclusive chains. A node description fixes its identity,
complete block support and live successor cell. The ghost list determines
the successor of each node and decreases at every unfolding. -/
noncomputable section
namespace Theseus.Framework.Segments
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Shape (α : Type) where
  loc : α → Addr
  link : α → Addr
  element : Ty
  generation : α → Nat
  owns : α → Nat → Prop
  issue : α → Addr → Batch
  root : ∀ x, owns x (loc x).block
  pointer : ∀ x a, (cellKey (link x),.cell (generation x) (.ptr element) .live (.ptr a)) ∈ issue x a
  unique : ∀ x a, ((issue x a).map Prod.fst).Nodup
  owner : ∀ {x a j}, ownerKey j ∈ (issue x a).map Prod.fst ↔ owns x j
  member : ∀ {x a k}, k ∈ (issue x a).map Prod.fst → owns x k.1

namespace Shape
variable {α : Type} (d : Shape α) {γ : GName} {m out : Memory}
  {x : α} {xs ys : List α} {a b c : Addr} {j : Nat} {k : Key}

def front : List α → Addr → Addr
  | [],stop => stop
  | x::_,_ => d.loc x

def rows : List α → Addr → Batch
  | [],_ => []
  | x::xs,b => d.issue x (d.front xs b) ++ rows xs b

def path (γ : GName) : List α → Addr → Assertion
  | [],_ => iprop(emp)
  | x::xs,b => iprop(tickets γ (d.issue x (d.front xs b)) ∗ path γ xs b)

def inside (xs : List α) (j : Nat) := ∃ x ∈ xs, d.owns x j
def apart (xs ys : List α) := ∀ j, d.inside xs j → ¬d.inside ys j
def separate (xs : List α) := xs.Pairwise (fun x y => ∀ j, d.owns x j → ¬d.owns y j)

/-- A non-null end must be outside the owned blocks, including member
blocks. The null case is discharged by physical validity at use. -/
def clear (xs : List α) (b : Addr) := b = .null ∨ ¬d.inside xs b.block

def segment (γ : GName) (a : Addr) (xs : List α) (b : Addr) := iprop(
  ⌜a = d.front xs b ∧ d.clear xs b⌝ ∗ d.path γ xs b)

@[simp] theorem inside_cons : d.inside (x::xs) j ↔ d.owns x j ∨ d.inside xs j := by
  simp [inside]

theorem clear_append : d.clear (xs ++ ys) b ↔ d.clear xs b ∧ d.clear ys b := by
  have both : d.inside (xs ++ ys) b.block ↔ d.inside xs b.block ∨ d.inside ys b.block := by
    simp [inside,or_and_right,exists_or]
  by_cases h : b = .null
  · exact ⟨fun _ => ⟨.inl h,.inl h⟩,fun _ => .inl h⟩
  · simp [clear,h,both]

theorem owner_mem : ownerKey j ∈ (d.rows xs b).map Prod.fst ↔ d.inside xs j := by
  induction xs with
  | nil => simp [rows,inside]
  | cons x xs ih =>
    simp only [rows,List.map_append,List.mem_append,d.owner,ih,d.inside_cons]

theorem support (mem : k ∈ (d.rows xs b).map Prod.fst) : d.inside xs k.1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [rows,List.map_append,List.mem_append] at mem
    exact d.inside_cons.mpr (mem.imp d.member ih)

theorem unique_iff : ((d.rows xs b).map Prod.fst).Nodup ↔ d.separate xs := by
  induction xs with
  | nil => simp [rows,separate]
  | cons x xs ih =>
    rw [rows,List.map_append,List.nodup_append,ih]
    unfold separate
    rw [List.pairwise_cons]
    constructor
    · rintro ⟨_,sep,diff⟩
      exact ⟨fun y hy j hx hj =>
        diff _ (d.owner.mpr hx) _ (d.owner_mem.mpr ⟨y,hy,hj⟩) rfl,sep⟩
    · rintro ⟨disjoint,sep⟩
      refine ⟨d.unique _ _,sep,?_⟩
      rintro k hk _ hj rfl
      obtain ⟨y,hy,owns⟩ := d.support hj
      exact disjoint y hy _ (d.member hk) owns

theorem tickets_eq (γ : GName) (xs : List α) (b : Addr) :
    d.path γ xs b = tickets γ (d.rows xs b) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [path,rows,ih,(tickets.append _ _).to_eq]

theorem disjoint :
    d.path γ xs a ∗ d.path γ ys b ⊢ ⌜d.apart xs ys⌝ := by
  rw [d.tickets_eq,d.tickets_eq]
  iintro H
  ihave %different := tickets.disjoint $$ H
  ipureintro
  exact fun _ left right => different _ (d.owner_mem.mpr left) (d.owner_mem.mpr right)

theorem children : d.path γ xs b ⊢ ⌜d.separate xs⌝ := by
  rw [d.tickets_eq]
  iintro H
  ihave %unique := tickets.nodup $$ H
  ipureintro
  exact d.unique_iff.mp unique

theorem identities (sep : d.separate xs) : (xs.map d.loc).Nodup := by
  unfold separate at sep
  rw [List.Nodup,List.pairwise_map]
  exact sep.imp (fun {x y} diff eq => diff _ (d.root x) (by rw [eq]; exact d.root y))

theorem front_append : d.front (xs ++ ys) b = d.front xs (d.front ys b) := by
  cases xs <;> rfl

theorem rows_append : d.rows (xs ++ ys) b = d.rows xs (d.front ys b) ++ d.rows ys b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,rows,d.front_append,ih,rows,List.append_assoc]

theorem path_append (γ : GName) (xs ys : List α) (b : Addr) :
    d.path γ (xs ++ ys) b = iprop(d.path γ xs (d.front ys b) ∗ d.path γ ys b) := by
  rw [d.tickets_eq,d.rows_append,(tickets.append _ _).to_eq,d.tickets_eq,d.tickets_eq]

theorem empty : d.segment γ a [] b ⊣⊢ ⌜a = b⌝ := by
  simp only [segment,front,path]
  rw [sep_emp.to_eq]
  constructor
  · iintro %h; ipureintro; exact h.1
  · iintro %h; ipureintro; exact ⟨h,.inr (by simp [inside])⟩

theorem expose :
    d.segment γ a (x::xs) b ⊣⊢
      ⌜a = d.loc x ∧ d.clear [x] b⌝ ∗ tickets γ (d.issue x (d.front xs b)) ∗
        d.segment γ (d.front xs b) xs b := by
  have ends : d.clear (x::xs) b ↔ d.clear [x] b ∧ d.clear xs b :=
    d.clear_append (xs := [x])
  simp only [segment,front,path,ends]
  constructor
  · iintro ⟨%h,N,T⟩
    iframe N T
    isplitr
    · ipureintro; exact ⟨h.1,h.2.1⟩
    ipureintro; exact ⟨trivial,h.2.2⟩
  · iintro ⟨%h,N,%k,T⟩
    iframe N T
    ipureintro; exact ⟨h.1,h.2,k.2⟩

/-- Retain the terminal exclusion for the prefix. Even two separately
acyclic segments could otherwise close a cycle after concatenation. -/
theorem split :
    d.segment γ a (xs ++ ys) b ⊢ ⌜d.clear xs b⌝ ∗
      d.segment γ a xs (d.front ys b) ∗ d.segment γ (d.front ys b) ys b := by
  rw [segment,d.path_append]
  iintro ⟨%given,L,R⟩
  ihave %apart := d.disjoint $$ [$L $R]
  obtain ⟨left,right⟩ := d.clear_append.mp given.2
  have middle : d.clear xs (d.front ys b) := by
    cases ys with
    | nil => exact left
    | cons y ys => exact .inr fun bad => apart _ bad ⟨y,.head _,d.root y⟩
  unfold segment
  iframe L R
  isplitr
  · ipureintro; exact left
  isplitr
  · ipureintro; exact ⟨given.1.trans d.front_append,middle⟩
  ipureintro; exact ⟨rfl,right⟩

theorem append (endOK : d.clear xs c) :
    d.segment γ a xs b ∗ d.segment γ b ys c ⊢ d.segment γ a (xs ++ ys) c := by
  unfold segment
  rw [d.path_append]
  iintro ⟨⟨%left,L⟩,%right,R⟩
  obtain ⟨rfl,tail⟩ := right
  iframe L R
  ipureintro
  exact ⟨left.1.trans d.front_append.symm,d.clear_append.mpr ⟨endOK,tail⟩⟩

def Current (m : Memory) (xs : List α) (b : Addr) :=
  ∀ k e, (k,e) ∈ d.rows xs b → Valid m k e

theorem current :
    heap γ m ∗ d.path γ xs b ⊢ ⌜d.Current m xs b⌝ := by
  rw [d.tickets_eq]
  exact tickets.valid

theorem frame (h : d.Current m xs b)
    (same : ∀ j, d.inside xs j → out.blocks[j]? = m.blocks[j]?)
    (runtime : out.constantFloor = none) : d.Current out xs b := by
  intro k e mem
  exact (h k e mem).transport (same _ (d.support (List.mem_map_of_mem mem))) runtime

theorem present (h : d.Current m xs b) (mem : d.inside xs j) :
    j ≠ 0 ∧ ∃ block, m.blocks[j]? = some (some block) := by
  obtain ⟨⟨k,e⟩,row,eq⟩ := List.mem_map.mp ((d.owner_mem (b := b)).mpr mem)
  change k = ownerKey j at eq
  subst k
  have valid := h _ _ row
  refine ⟨?_,valid.present⟩
  cases valid with
  | allocation live => exact live.nz

theorem excludes (h : d.Current m xs b) (clear : d.clear xs b) :
    ¬d.inside xs b.block := by
  rcases clear with rfl | outside
  · exact fun bad => (d.present h bad).1 rfl
  · exact outside

theorem successor (h : d.Current m (x::xs) b) :
    m.load (.loc (d.link x)) = .ok (.ptr (d.front xs b)) := by
  have valid := h _ _ (List.mem_append_left _ (d.pointer x (d.front xs b)))
  generalize d.link x = loc at valid ⊢
  cases loc
  cases valid with
  | element slot => exact slot.load (by intro eq; cases eq)

theorem cover (layouts : ∀ x ∈ xs, ∀ next, Covers m (d.issue x next) (d.owns x)) :
    Covers m (d.rows xs b) (d.inside xs) := by
  induction xs with
  | nil => exact fun _ _ _ bad => (by simp [inside] at bad)
  | cons x xs ih =>
    intro k e ok mem
    exact (layouts x (.head _) (d.front xs b)).append
      (ih (fun y hy => layouts y (.tail _ hy))) _ _ ok (d.inside_cons.mp mem)

/-- A mutation must supply the concrete post-state. The changed region
covers every old ticket and the new path may add only fresh blocks. -/
theorem exchange
    (layouts : ∀ x ∈ xs, ∀ next, Covers m (d.issue x next) (d.owns x))
    (sep : d.separate ys) (post : d.Current out ys c)
    (source : ∀ j, d.inside ys j → d.inside xs j ∨ m.blocks.size ≤ j)
    (keep : ∀ j, j < m.blocks.size → ¬d.inside xs j → out.blocks[j]? = m.blocks[j]?)
    (runtime : out.constantFloor = none) :
    heap γ m ∗ d.path γ xs b ⊢ |==> (heap γ out ∗ d.path γ ys c) := by
  rw [d.tickets_eq,d.tickets_eq]
  exact heap.exchange (d.cover layouts) (d.unique_iff.mpr sep) post
    (fun _ h => source _ (d.support h)) keep runtime
end Shape
end Theseus.Framework.Segments

import Theseus.Framework.Structural
import Theseus.Library.Unique.Implementation
import Theseus.Library.Unique.Client
import Theseus.Library.Unique.ClientEntry

/-! Structural projection of an issued handle and an optional dynamic
pointee. The checked operation rules provide the lifetime changes. -/
noncomputable section
namespace Theseus.Tests.UniqueDescription
open Framework Framework.Structural Library Library.Unique Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def receiver (s : Site) : Description Point := fun q =>
  .require (s.root ≠ 0 ∧ s.root < s.member)
    (.product (.block s.root (· = s.header) (fun γ => owner γ s.root .auto ty 1))
      (Description.field s.member 0 (.ptr .int) .live (fun b => ∃ x, b = s.block x) ptr q))

def payload : Description (Nat × Int) := fun (j,x) =>
  .require (j ≠ 0)
    (.block j (fun b => b.storage = .dynamic false ∧ b.ty = some .int ∧ b.size = 1 ∧ Dynamic.Plain b)
      (fun γ => iprop(owner γ j (.dynamic false) .int 1 ∗ integer γ ⟨j,0⟩ 0 x)))

def item : Description Item := fun x =>
  (Description.product (receiver x.site) (Description.optional payload)) (targetOf x.held,x.held)

variable {s d : Site} {m out : Memory} {γ : GName} {p : Program}
  {q : Point} {h : Holding} {a : Item} {j : Nat}

theorem receiverLayout : (receiver s q).Valid m ↔ Layout m s := by
  constructor
  · rintro ⟨⟨nz,before⟩,⟨_,root,rfl⟩,⟨_,member,⟨v,rfl⟩,_⟩,_⟩
    exact ⟨nz,before,root,v,member⟩
  · intro l
    obtain ⟨v,hv⟩ := l.member
    refine ⟨⟨l.nz,l.before⟩,⟨_,l.header,rfl⟩,
      ⟨_,hv,⟨v,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
    change ∀ k ∈ [s.root], k ∉ [s.member]
    simpa only [List.mem_singleton,forall_eq] using Nat.ne_of_lt l.before

theorem payloadLayout : (Description.optional payload h).Valid m ↔ Target m (targetOf h) := by
  rcases h with _|⟨j,x⟩
  · exact Iff.rfl
  constructor
  · rintro ⟨nz,b,hb,kind,t,n,valid⟩
    exact ⟨b,⟨nz,hb,kind,t,n⟩,valid⟩
  · rintro ⟨b,alloc,valid⟩
    exact ⟨alloc.nz,b,alloc.present,alloc.storage,alloc.ty,alloc.extent,valid⟩

theorem receiverSupport : j ∈ (receiver s q).support ↔ s.ownsBlock j := by
  change j ∈ [s.root,s.member] ↔ _
  simp [Site.ownsBlock]

theorem payloadSupport : j ∈ (Description.optional payload h).support ↔ targetOf h = some j := by
  rcases h with _|⟨k,x⟩
  · simp [Description.optional,Structural.Shape.support,targetOf]
  · change j ∈ [k] ↔ some k = some j
    simp [eq_comm]

theorem support : j ∈ (item a).support ↔ a.site.ownsBlock j ∨ targetOf a.held = some j := by
  rw [item,Description.product,Structural.Shape.support,List.mem_append,
      receiverSupport,payloadSupport]

theorem valid : (item a).Valid m ↔ concrete.valid m a.site a.held := by
  rw [item,Description.product,Structural.Shape.Valid,receiverLayout,payloadLayout]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨l,t⟩
    refine ⟨l,t,?_⟩
    intro i hi active
    have point := payloadSupport.mp active
    rw [point] at t
    exact Layout.outside l t (receiverSupport.mp hi)

theorem handleEq : (receiver s q).issued γ = handle γ s q := by
  apply BIBase.BiEntails.to_eq
  simp only [receiver,Description.field,Structural.Shape.issued,handle,record,tickets,owner,cell,Site.field]
  constructor
  · iintro ⟨R,M,X⟩; iframe
  · iintro ⟨R,M,X,-⟩; iframe

theorem assetEq : (Description.optional payload h).issued γ = asset γ h := by
  rcases h with _|⟨j,x⟩ <;> rfl

theorem issued : (item a).issued γ = concrete.own γ a.site a.held := by
  rw [item,Description.product,Structural.Shape.issued,handleEq,assetEq]
  rfl

def registration : Description.Registration item where
  id a := a.site.id
  root a := a.site.root
  dtor _ := some dtorName
  cost _ := 1
  contains _ := support.mpr (.inl (.inl rfl))
  active h := concrete.active (valid.mp h).1

def table := Description.table item registration

theorem scope (xs : List Item) : table.scope xs = lexical xs := by
  have exits : xs.filterMap table.pending = xs.map (fun a => (dtorName,.loc a.site.loc)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.filterMap_cons,List.map_cons,ih]
      rfl
  rw [Automatic.Table.scope,exits]
  rfl

theorem cleanup (link : Header.Linked library p) (live : table.valid m a)
    (room : m.blocks.size + table.cost a ≤ 2^31) (k : Code) (vs : Stack) :
    Rule γ p (.live (.destroy dtorName (.loc a.site.loc) :: k) vs m) m
      (table.resource γ a) k vs (fun e out ev => iprop(⌜e = .fall ∧ ev = entry a.site ∧
        Destroyed a.site (targetOf a.held) m out⌝)) := by
  change Rule _ _ _ _ ((item a).issued γ) _ _ _
  rw [issued]
  exact (implementation link).destroy _ _ _ _ _ _ (valid.mp live) room

def generated : Unique.View where
  live m s := (receiver s none).Valid m
  hold γ s q := (receiver s q).issued γ
  address h := concrete.address (receiverLayout.mp h)
  bound h := concrete.bound (receiverLayout.mp h)
  active h := registration.active (x := ⟨_,none⟩) (valid.mpr ⟨receiverLayout.mp h,trivial⟩)
  present h own := h.present (receiverSupport.mpr own)
  frame h same := h.preserve (fun k hk => same k (receiverSupport.mp hk))
  distinct := by
    intro γ s d q r
    rw [handleEq,handleEq]
    exact handle.exclusive
  outside h := (receiverLayout.mp h).outside
  separate a b := (receiverLayout.mp a).separate (receiverLayout.mp b)

theorem generated_eq : generated = concrete := by
  have live : (fun m s => (receiver s none).Valid m) = Unique.Layout := by
    funext m s
    exact propext receiverLayout
  have own : (fun γ s q => (receiver s q).issued γ) = handle := by
    funext γ s q
    exact handleEq
  unfold generated concrete
  simp only [live,own]

theorem checked (link : Header.Linked library p) : Spec p generated := by
  rw [generated_eq]
  exact implementation link

theorem bundle (xs : List Item) : table.bundle γ xs = concrete.items γ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Automatic.Table.bundle,Unique.View.items,ih]
    change iprop((item x).issued γ ∗ _) = _
    rw [issued]

theorem observe (link : Header.Linked library p) (live : table.valid m a)
    {k : Code} {vs : Stack} (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Invocation γ p getName [.ptr a.site.loc] m ((receiver a.site (targetOf a.held)).issued γ)
      k vs (observed generated γ m a.site (targetOf a.held)) := by
  have ok := valid.mp live
  apply (checked link).get _ _ _ _ _ _ ordinary _ ok.2 room
  exact receiverLayout.mpr ok.1

/-- Self assignment uses exactly one item. The actual distinct rule
consumes two complete items and returns a live, empty source. -/
theorem movePair (link : Header.Linked library p) {b : Item}
    (left : table.valid m a) (right : table.valid m b)
    {k : Code} {vs : Stack} (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 5 ≤ 2^31) :
    Invocation γ p assignName [.ptr a.site.loc,.loc b.site.loc] m
      iprop(table.resource γ a ∗ table.resource γ b) k vs
      (movedTo generated γ m a.site b.site a.held b.held) := by
  have ops := checked link
  rw [generated_eq] at ops ⊢
  change Invocation _ _ _ _ _ iprop((item a).issued γ ∗ (item b).issued γ) _ _ _
  rw [issued,issued]
  exact ops.assign _ _ _ _ _ _ _ _ ordinary (valid.mp left) (valid.mp right) room

theorem selfMove (link : Header.Linked library p) (live : table.valid m a)
    {k : Code} {vs : Stack} (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Invocation γ p assignName [.ptr a.site.loc,.loc a.site.loc] m (table.resource γ a)
      k vs (unchanged generated γ m a.site a.held) := by
  have ops := checked link
  rw [generated_eq] at ops ⊢
  change Invocation _ _ _ _ _ ((item a).issued γ) _ _ _
  rw [issued]
  exact ops.self _ _ _ _ _ _ ordinary (valid.mp live) room

theorem duplicate : ¬ ((item a).product (item a)).Valid m :=
  fun h => Structural.Shape.separated h (registration.contains a) (registration.contains a)

theorem selfAsDistinct {b : Item} (same : a.site.root = b.site.root) :
    table.resource γ a ∗ table.resource γ b ⊢ False := by
  change iprop((item a).issued γ ∗ (item b).issued γ) ⊢ _
  rw [issued,issued]
  iintro H
  ihave %away := concrete.away (a := a) (b := b) $$ H
  exact (away.1 same).elim

theorem garbage {xs : List Item} {rest : List Scope} {n : Nat} {v : Block}
    (left : m.blocks[j]? = some (some v)) (missing : ¬owns xs j) :
    ¬ Automatic.Frame table.book xs rest n m := by
  intro bad
  obtain ⟨a,ha,mem⟩ := bad.cover _ _ left
  exact missing ⟨a,ha,support.mp mem⟩

theorem callerA : VerifiedMain programA (· = 42) (fun _ => False) :=
  Client.callerA entryA (checked linkA)

theorem callerB : VerifiedMain programB (· = 20) (fun _ => False) :=
  Client.callerB entryB (checked linkB)

#print axioms receiverLayout
#print axioms payloadLayout
#print axioms support
#print axioms valid
#print axioms issued
#print axioms scope
#print axioms cleanup
#print axioms generated_eq
#print axioms checked
#print axioms bundle
#print axioms observe
#print axioms movePair
#print axioms selfMove
#print axioms duplicate
#print axioms selfAsDistinct
#print axioms garbage
#print axioms callerA
#print axioms callerB
end Theseus.Tests.UniqueDescription

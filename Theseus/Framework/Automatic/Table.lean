import Theseus.Framework.Automatic.Ledger
import Theseus.Framework.Automatic.Finish

/-! A lexical ledger for mixed scalar and class objects. Each item
describes its visible binding and private footprint. The proof checks
the explicit destruction obligations derived by Memory.interleaveExits,
so an omitted or wrongly ordered exit cannot justify a cleanup. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Table (α : Type) where
  id : α → String
  root : α → Nat
  owned : α → List Nat
  dtor : α → Option String
  resource : GName → α → Assertion
  valid : Memory → α → Prop
  cost : α → Nat
  contains : ∀ a, root a ∈ owned a
  active : ∀ {m a}, valid m a → ∃ b, m.blocks[root a]? = some (some b) ∧ b.phase = .live
  present : ∀ {m a j}, valid m a → j ∈ owned a → ∃ b, m.blocks[j]? = some (some b)
  keep : ∀ {m out a}, valid m a → (∀ j ∈ owned a, out.blocks[j]? = m.blocks[j]?) →
    out.blocks[0]? = some none → out.constantFloor = none → valid out a

variable {α : Type} {T : Table α} {p : Program} {m mid out : Memory} {rest : List Scope}
  {xs ys zs : List α} {n j : Nat} {a b : α} {γ : GName} {k : Code} {vs : Stack}

namespace Table

def loc (T : Table α) (a : α) : Addr := ⟨T.root a,0⟩

def pending (T : Table α) (a : α) : Option (String × Value) :=
  (T.dtor a).map (fun d => (d,.loc (T.loc a)))

def scope (T : Table α) (xs : List α) : Scope :=
  {names := xs.map fun a => (T.id a,T.loc a)
   owned := xs.map T.root
   exits := xs.filterMap T.pending}

def entry (T : Table α) (a : α) : String × Value :=
  ((T.dtor a).getD "",.loc (T.loc a))

def ordered (T : Table α) (xs : List α) : Prop :=
  Memory.interleaveExits (T.scope xs).owned (T.scope xs).exits = xs.map T.entry

def apart (T : Table α) (a b : α) : Prop :=
  ∀ j ∈ T.owned a, j ∉ T.owned b

instance (a b : α) : Decidable (T.apart a b) := by unfold apart; infer_instance

def separate (T : Table α) (xs : List α) := xs.Pairwise T.apart

instance (xs : List α) : Decidable (T.separate xs) := by unfold separate; infer_instance

theorem symm : Std.Symm T.apart :=
  ⟨fun _ _ h j p q => h j q p⟩

def bundle (T : Table α) (γ : GName) : List α → Assertion
  | [] => iprop(emp)
  | a::xs => iprop(T.resource γ a ∗ bundle T γ xs)

/-- The right time to run an exit can depend on the older bindings.
A policy supplies only a proposition about a complete inventory. The
provider must still prove actual cleanup under that proposition. -/
def packedWith (T : Table α) (ready : List α → Prop) (γ : GName) (xs : List α) : Assertion :=
  match xs with
  | [] => iprop(emp)
  | _::_ => iprop(⌜T.separate xs ∧ ready xs⌝ ∗ T.bundle γ xs)

abbrev packed (T : Table α) := T.packedWith T.ordered

def book (T : Table α) : Ledger α where
  valid := T.valid
  support a j := j ∈ T.owned a
  scope := T.scope
  resources := T.packed
  blank := rfl
  unit _ := rfl
  bound := fun h ha => by
    obtain ⟨_,present⟩ := T.present h ha
    exact (Array.getElem?_eq_some_iff.mp present).choose
  present := T.present
  preserve := T.keep

def bookWith (T : Table α) (ready : List α → Prop) : Ledger α :=
  { T.book with resources := T.packedWith ready }

variable {ready : List α → Prop}

theorem unpackWith (nil : ready []) :
    T.packedWith ready γ xs ⊢ ⌜T.separate xs ∧ ready xs⌝ ∗ T.bundle γ xs := by
  cases xs with
  | nil =>
    simp only [packedWith,bundle]
    iintro _
    iframe
    ipureintro
    exact ⟨.nil,nil⟩
  | cons => exact .rfl

theorem packWith (apart : T.separate xs) (order : ready xs) :
    T.bundle γ xs ⊢ T.packedWith ready γ xs := by
  cases xs with
  | nil => exact .rfl
  | cons =>
    rw [packedWith]
    iintro B
    iframe B
    ipureintro
    exact ⟨apart,order⟩

theorem unpack : T.packed γ xs ⊢ ⌜T.separate xs ∧ T.ordered xs⌝ ∗ T.bundle γ xs :=
  unpackWith rfl

theorem pack (disjoint : T.separate xs) (order : T.ordered xs) :
    T.bundle γ xs ⊢ T.packed γ xs := packWith disjoint order

theorem perm (permutation : xs.Perm ys) : T.bundle γ xs ⊢ T.bundle γ ys := by
  induction permutation with
  | nil => exact .rfl
  | cons _ _ ih => exact sep_mono_right ih
  | swap =>
    simp only [bundle]
    iintro ⟨A,B,C⟩
    iframe
  | trans _ _ ih ih' => exact ih.trans ih'

theorem arrange (disjoint : T.separate xs) (permutation : xs.Perm (ys ++ zs)) :
    Separate T.book ys zs := by
  have sep := permutation.pairwise_iff (fun {_ _} => T.symm.symm _ _) |>.mp disjoint
  have split := (List.pairwise_append.mp sep).2.2
  rintro j ⟨a,ha,wa⟩ ⟨b,hb,wb⟩
  exact split a ha b hb j wa wb

theorem extract (permutation : xs.Perm (a::ys)) (ok : Frame T.book xs rest n m) :
    T.valid m a := ok.live a (permutation.mem_iff.mpr (.head _))

theorem lookup {id : String} (ok : Frame T.book xs rest n m)
    (bound : (T.scope xs).names.lookup id = some (T.loc a)) :
    m.lookup id = .ok (.loc (T.loc a)) := by
  simp [Memory.lookup,ok.scopes,book,bound,Pure.pure,Except.pure]

theorem binding {id : String} {ws : List α}
    (cut : Edit T.id id a b xs ys zs ws) :
    (T.scope xs).names.lookup id = some (T.loc a) := by
  induction cut with
  | here hit => simp [scope,hit]
  | there miss _ ih =>
    simp only [scope,List.map_cons,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm miss)]
    exact ih

theorem accessed {id : String} {ws : List α}
    (ok : Frame T.book xs rest n m) (cut : Edit T.id id a b xs ys zs ws) :
    m.lookup id = .ok (.loc (T.loc a)) := lookup ok (binding cut)

/-! Fold arbitrary item costs and destructor contracts right-to-left in
source order. Events are concatenated at the actual continuation. -/

def charge (T : Table α) : List α → Nat
  | [] => 0
  | a::xs => T.cost a + charge T xs

def code (T : Table α) (xs : List α) : Code :=
  xs.map fun a => .destroy (T.entry a).1 (T.entry a).2

structure Step (T : Table α) (a : α) (m out : Memory) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + T.cost a
  zero : out.blocks[0]? = some none
  runtime : out.constantFloor = none
  keep : ∀ j, j < m.blocks.size → j ∉ T.owned a → out.blocks[j]? = m.blocks[j]?
  expired : ∀ j ∈ T.owned a, out.blocks[j]? = some none
  retired : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none

def Destructor (T : Table α) (p : Program) :=
  ∀ {m γ k vs} a, T.valid m a → m.blocks.size + T.cost a ≤ 2^31 →
    Rule γ p (.live (.destroy (T.entry a).1 (T.entry a).2 :: k) vs m) m (T.resource γ a)
      k vs (fun e out _ => iprop(⌜e = .fall ∧ T.Step a m out⌝))

structure Cleared (T : Table α) (xs : List α) (m out : Memory) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + T.charge xs
  keep : ∀ j, j < m.blocks.size → ¬T.book.owns xs j → out.blocks[j]? = m.blocks[j]?
  only : ∀ j b, out.blocks[j]? = some (some b) →
    m.blocks[j]? = some (some b) ∧ ¬T.book.owns xs j

theorem Cleared.cons (head : T.Step a m mid) (tail : T.Cleared xs mid out) :
    T.Cleared (a::xs) m out := by
  have owns : ∀ j, T.book.owns (a::xs) j ↔ j ∈ T.owned a ∨ T.book.owns xs j := by
    simp [Ledger.owns,book]
  refine ⟨tail.scopes.trans head.scopes,by rw [tail.size,head.size,charge,Nat.add_assoc],?_,?_⟩
  · intro j lt outside
    rw [owns,not_or] at outside
    exact (tail.keep j (by rw [head.size]; omega) outside.2).trans (head.keep j lt outside.1)
  intro j b alive
  obtain ⟨before,other⟩ := tail.only j b alive
  have ne : mid.blocks[j]? ≠ some none := by simp [before]
  have prior := Nat.lt_of_not_ge (fun ge => ne (head.retired j ge
    (Array.getElem?_eq_some_iff.mp before).choose))
  have untouched : j ∉ T.owned a := fun h => ne (head.expired j h)
  exact ⟨(head.keep _ prior untouched).symm.trans before,
    (not_congr (owns j)).mpr (not_or.mpr ⟨untouched,other⟩)⟩

theorem remaining (valid : ∀ b ∈ xs, T.valid m b) (disjoint : ∀ b ∈ xs, T.apart a b)
    (first : T.Step a m out) :
    ∀ b ∈ xs, T.valid out b := by
  intro b mem
  have live := valid b mem
  exact T.keep live (fun j w => first.keep j (T.book.bound live w)
    (fun h => disjoint _ mem j h w)) first.zero first.runtime

theorem Destructor.all (spec : T.Destructor p) (live : ∀ a ∈ xs, T.valid m a)
    (apart : T.separate xs) (room : m.blocks.size + T.charge xs ≤ 2^31) :
    Rule γ p (.live (T.code xs ++ k) vs m) m (T.bundle γ xs) k vs
      (fun e out _ => iprop(⌜e = .fall ∧ T.Cleared xs m out⌝)) := by
  induction xs generalizing m with
  | nil =>
    refine Rule.lift (out := m) (exit := .fall) (word := []) Segment.refl ?_
    iintro ⟨W,-⟩
    imodintro
    iframe W
    ipureintro
    exact ⟨rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ h => ⟨h,by simp [Ledger.owns]⟩⟩
  | cons a xs ih =>
    obtain ⟨apart,sep⟩ := List.pairwise_cons.mp apart
    rw [charge] at room
    have first := spec (γ := γ) (k := T.code xs ++ k) (vs := vs) a
      (live a (.head _)) (by omega)
    rw [bundle]
    intro hist post frame next
    refine first.frame (T.bundle γ xs) hist post frame ?_
    intro e mid v
    iintro ⟨W,⟨%facts,Tail⟩,F⟩
    obtain ⟨rfl,head⟩ := facts
    have valid := remaining (fun b h => live b (.tail _ h)) apart head
    have tail := ih valid sep (by rw [head.size]; omega)
    simp only [resume]
    iapply tail (hist ++ v) post frame (fun e out w => by
      iintro ⟨W,%post,F⟩
      obtain ⟨rfl,last⟩ := post
      rw [List.append_assoc]
      iapply next .fall out (v ++ w)
      iframe W F
      ipureintro
      exact ⟨rfl,last.cons head⟩) $$ [$W $Tail $F]

/-! Restore the enclosing scope, including frames and possible live
exceptions outside the lexical inventory. -/

theorem actionsOf (live : ∀ a ∈ xs, T.valid m a) (scope : m.scopes = T.scope xs :: rest) :
    m.actions = Memory.interleaveExits (T.scope xs).owned (T.scope xs).exits := by
  let active := fun id : Nat => m.blocks[id]?.join.any fun b =>
    b.phase != .ended || b.owedAt.isSome
  have valid : ∀ a ∈ xs, active (T.root a) = true := by
    intro a ha
    obtain ⟨b,live,phase⟩ := T.active (live _ ha)
    simp [active,live,phase]
    exact Or.inl rfl
  have roots : (T.scope xs).owned.filter active = (T.scope xs).owned := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact valid _ ha
  have dtors : (T.scope xs).exits.filter (fun item =>
      match item.2 with | .loc addr => active addr.block | _ => false) = (T.scope xs).exits := by
    apply List.filter_eq_self.mpr
    intro item mem
    obtain ⟨a,ha,q⟩ := List.mem_filterMap.mp mem
    unfold pending at q
    obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp q
    exact valid _ ha
  simp only [Memory.actions,scope]
  change Memory.interleaveExits ((T.scope xs).owned.filter active) _ = _
  rw [roots]
  exact congrArg (Memory.interleaveExits (T.scope xs).owned) dtors

theorem actions (live : ∀ a ∈ xs, T.valid m a) (scope : m.scopes = T.scope xs :: rest)
    (order : T.ordered xs) : m.actions = xs.map T.entry :=
  (actionsOf live scope).trans order

theorem exit (live : ∀ a ∈ xs, T.valid m a) (scope : m.scopes = T.scope xs :: rest)
    (order : T.ordered xs) :
    To p (.live (.leave :: k) vs m) (.live (T.code xs ++ .expire :: k) vs m) := by
  refine Segment.one ?_ rfl
  change [State.live (cleanupCode m ++ k) vs m] = _
  simp [cleanupCode,actions live scope order,code,Function.comp_def]

theorem leaveGone {sc : Scope} (scope : m.scopes = sc :: rest)
    (gone : ∀ i ∈ sc.owned, ∀ b, m.blocks[i]? ≠ some (some b)) :
    m.leave = {m with scopes := rest} := by
  simp only [Memory.leave,scope]
  generalize sc.owned = ids at gone ⊢
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have tail := ih (fun _ h => gone _ (.tail _ h))
    rw [List.foldl_cons]
    rcases h : m.blocks[i]? with _ | (_ | b)
    · cases n : m.blocks.size <;> simpa [Memory.expire,n,Memory.retire,h] using tail
    · cases n : m.blocks.size <;> simpa [Memory.expire,n,Memory.retire,h] using tail
    · exact (gone _ (.head _) b h).elim

theorem Cleared.leave (done : T.Cleared xs m out) (scope : m.scopes = T.scope xs :: rest) :
    out.leave = {out with scopes := rest} := by
  apply leaveGone (done.scopes.trans scope)
  intro i hi b alive
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  exact (done.only _ _ alive).2 ⟨a,ha,T.contains a⟩

/-- A policy proves only the machine transition on the unpacked inventory.
The adapter handles the ledger and its spatial resources for every policy. -/
def Dispose (T : Table α) (p : Program) (xs : List α) :=
  ∀ {m : Memory} {rest : List Scope} {γ : GName} {k : Code} {vs : Stack},
    (∀ a ∈ xs, T.valid m a) → m.scopes = T.scope xs :: rest →
    (Memory.mk m.blocks rest).constantFloor = none →
    m.blocks.size + T.charge xs ≤ 2^31 → T.separate xs →
    Rule γ p (.live (.leave :: k) vs m) m (T.bundle γ xs) k vs
      (fun e out _ => iprop(⌜e = .fall ∧ Remaining T.book xs rest m out (T.charge xs)⌝))

theorem cleanupWith (nil : ready []) (dispose : ready xs → T.Dispose p xs) :
    Cleanup (T.bookWith ready) p xs (T.charge xs) := by
  intro m rest γ k vs live sc rt room
  have inspect : heap γ m ∗ T.packedWith ready γ xs ⊢ ⌜T.separate xs ∧ ready xs⌝ := by
    iintro ⟨-,H⟩
    ihave ⟨F,-⟩ := unpackWith nil $$ H
    iexact F
  apply Rule.inspect inspect
  rintro ⟨apart,order⟩
  refine Rule.consequence (dispose order live sc rt room apart) ?_ ?_
  · iintro H
    ihave ⟨-,B⟩ := unpackWith nil $$ H
    iexact B
  · intro e out events
    iintro %facts
    obtain ⟨rfl,gone⟩ := facts
    ipureintro
    exact ⟨rfl,gone.scopes,gone.size,gone.keep,gone.only⟩

theorem Destructor.cleanup (spec : T.Destructor p) :
    Cleanup T.book p xs (T.charge xs) := by
  apply cleanupWith (ready := T.ordered) rfl
  intro order m rest γ k vs live scope rt room apart
  intro h Q R next
  apply To.wp (exit live scope order)
  refine spec.all live apart room h Q R ?_
  intro e mid w
  iintro ⟨W,%facts,F⟩
  obtain ⟨rfl,done⟩ := facts
  have finish : To p (.live (.expire :: k) vs mid) (.live k vs {mid with scopes := rest}) := by
    rw [← done.leave scope]
    exact Segment.one rfl rfl
  have shift : heap γ mid ⊢ heap γ {mid with scopes := rest} := heap.transport (fun _ _ h => h) rt
  ihave W := shift $$ W
  simp only [resume]
  iapply finish.wp (next .fall {mid with scopes := rest} w)
  iframe W F
  ipureintro
  exact ⟨rfl,rfl,done.size,done.keep,done.only⟩

end Table

end Theseus.Framework.Automatic

import Theseus.Library.Queue.History

/-!
The output lies immediately beyond the borrowed prefix in the same allocation.
The caller starts inside a fresh lexical scope. All operations run with their
actual argument expressions and every pop reads back its output. Scope exit
returns the whole slice, including the final output and the untouched suffix.
-/

noncomputable section
namespace Theseus.Tests.QueueEndpoint
open Library Library.Queue Library.Queue.Trace Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : Queue.View} {f : Fresh} {n g size : Nat}
  {m mid out : Memory} {γ : GName} {k : Code} {vs : Stack} {kind : Storage}
  {cells suffix : List Int} {old : Int} {ops : List Op} {i : Info} {arg cap : Expr}

/-- Memory before entering the lexical scope. The array is owned outside it. -/
def parent (f : Fresh) : Memory := ⟨f.bs,f.rest⟩

theorem schedule (fresh : f.sc = {}) (sc : m.scopes = f.scheduled :: f.rest)
    (live : V.live f.site n m) :
    m.actions = [("",.loc f.site.loc)] := by
  obtain ⟨b,hb,phase⟩ := V.active live
  have self : (Value.loc f.site.loc == Value.loc f.site.loc) = true := by
    change (f.site.root == f.site.root && 0 == 0) = true
    simp
  unfold Site.loc at self
  unfold Fresh.site at hb self
  simp [Memory.actions,sc,Fresh.scheduled,Fresh.named,Memory.schedule,fresh,
    Fresh.site,Site.loc,hb,phase,show (Phase.live != Phase.ended) = true by rfl,
    Memory.interleaveExits,self]

theorem finish (fresh : f.sc = {}) (sc : mid.scopes = f.scheduled :: f.rest)
    (gone : Destroyed f.site mid out) :
    out.leave = {out with scopes := f.rest} := by
  have dead : out.blocks[f.bs.size]? = some none :=
    gone.retired _ ⟨Nat.le_refl _,Nat.le_add_right ..⟩
  have retire : Memory.retire out.blocks.size out.blocks f.bs.size = out.blocks := by
    cases out.blocks.size <;> simp [Memory.retire,dead]
  simp [Memory.leave,gone.scopes,sc,Fresh.scheduled,Fresh.named,Memory.schedule,fresh,
    Fresh.site,Site.loc,dead,Memory.expire,retire]

/-- The exact combined cost includes reservation, all successful and failed
calls and retirement. Only the old buffer block can have different cells. -/
theorem effects (fresh : f.sc = {}) (born : Constructed f m)
    (changes : Changes m mid n (area f.site (advance f.base g)))
    (gone : Destroyed f.site mid out) :
    Changes (parent f) out.leave (8 + n) (· = f.base.block) := by
  have leave := finish fresh (changes.scopes.trans born.scopes) gone
  rw [leave]
  have earlier (j : Nat) (lt : j < f.bs.size) : ¬f.site.ownsBlock j :=
    fun inside => Nat.not_le_of_lt lt inside.1
  have whole : out.blocks.size = f.bs.size + 8 + n :=
    by rw [gone.size,changes.size,born.size]
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · change out.blocks.size = f.bs.size + (8 + n)
    rw [whole,Nat.add_assoc]
  · intro j lo hi
    change f.bs.size ≤ j at lo
    change j < out.blocks.size at hi
    by_cases here : f.site.ownsBlock j
    · exact gone.retired j here
    change out.blocks[j]? = some none
    rw [gone.same j here]
    by_cases first : j < m.blocks.size
    · apply changes.dead
      refine born.retired j ?_ first
      change ¬ (f.bs.size ≤ j ∧ j ≤ f.bs.size + 4) at here
      omega
    · exact changes.retired j (Nat.le_of_not_lt first) (gone.size ▸ hi)
  · intro j h
    have lt : j < f.bs.size := (Array.getElem?_eq_some_iff.mp h).choose
    exact (gone.same j (earlier j lt)).trans (changes.dead j ((born.prior j lt).trans h))
  · intro j b h
    have lt : j < f.bs.size := (Array.getElem?_eq_some_iff.mp h).choose
    obtain ⟨data,eq⟩ := changes.shape j b ((born.prior j lt).trans h)
    exact ⟨data,(gone.same j (earlier j lt)).trans eq⟩
  · intro j lt elsewhere
    have prev := earlier j lt
    have away : ¬area f.site (advance f.base g) j := by
      rintro (inside|eq|eq)
      · exact prev inside
      · exact elsewhere eq
      · exact elsewhere eq
    have bound : j < m.blocks.size := by
      change j < f.bs.size at lt
      rw [born.size]
      omega
    exact (gone.same j prev).trans ((changes.same j bound away).trans (born.prior j lt))

abbrev Calls (p : Program) (V : Queue.View) (f : Fresh) (n : Nat) :=
  Inputs p V f.site n (advance f.base n) (f.scheduled :: f.rest)

def answers (n : Nat) (ops : List Op) : List Reply := (history (Fifo.step n) [] ops).1

def supply (f : Fresh) (γ : GName) (g : Nat) (kind : Storage) (size : Nat)
    (cells : List Int) (old : Int) (suffix : List Int) : Assertion := iprop(
  slice γ f.base g (cells ++ old :: suffix) ∗ owner γ f.base.block kind .int size)

def returned (f : Fresh) (γ : GName) (g : Nat) (kind : Storage) (size n : Nat)
    (ops : List Op) (old : Int) (suffix : List Int) : Ensures :=
  fun e out word => iprop(∃ data : List Int,
    ⌜e = .fall ∧ word = [] ∧ data.length = n ∧
      Changes (parent f) out (8 + budget ops) (· = f.base.block) ∧
      Range out f.base (n + 1 + suffix.length)⌝ ∗
    supply f γ g kind size data ((answers n ops).foldl current old) suffix)

def script (d : Calls p V f n) (i : Info) (arg cap : Expr) (ops : List Op) (k : Code) : Code :=
  .exec (f.stmt i arg cap) :: ops.flatMap d.code ++ (.leave :: k)

/-- This is a public consumer over any view of the five queue contracts.
The output is the first live cell following the queue, with arbitrary trailing
elements. The caller retains the sole allocation ticket across the whole scope. -/
def Contract (p : Program) (V : Queue.View) : Prop :=
  ∀ (f : Fresh) (cells suffix : List Int) (old : Int) (d : Calls p V f cells.length)
      (i : Info) (arg cap : Expr) (ops : List Op) (k : Code) (vs : Stack)
      (γ : GName) (g : Nat) (kind : Storage) (size : Nat),
    f.sc = {} → i.ty = Queue.ty →
    Eval p arg f.destination (.ptr f.base) f.destination →
    Eval p cap f.destination (.num cells.length) f.destination →
    Range (parent f) f.base (cells.length + 1 + suffix.length) →
    0 < cells.length → cells.length ≤ 2^30 →
    Object.Ordinary k → Legal cells.length [] old ops →
    f.bs.size + 8 + budget ops ≤ 2^31 →
    Rule γ p (.live (script d i arg cap ops k) vs f.before) f.before
      (supply f γ g kind size cells old suffix)
      k ((answers cells.length ops).foldl record vs)
      (returned f γ g kind size cells.length ops old suffix)

theorem useQueue (spec : Spec p V) : Contract p V := by
  intro f cells suffix old d i arg cap ops k vs γ g kind size fresh typed ptr count
    range pos limit ordinary legal room hist post F next
  have available : Range f.before f.base cells.length := by
    have smaller : Range (parent f) f.base cells.length :=
      range.sub (i := 0) (j := cells.length) (by omega)
    refine ⟨smaller.nz,smaller.allocated,?_⟩
    simp only [Fresh.before,fresh]
    exact smaller.runtime
  let calls := ops.flatMap d.code ++ (.leave :: k)
  let a := advance f.base cells.length
  let T := slice γ (advance a 1) g suffix
  let O := owner γ f.base.block kind .int size
  have build := spec.construct f γ g cells i arg cap calls vs typed ptr count
    available pos limit (by omega)
  refine BIBase.Entails.trans (Q := iprop(heap γ f.before ∗ slice γ f.base g cells ∗
    output a g old γ ∗ T ∗ O ∗ F)) ?_ (build hist post iprop(output a g old γ ∗ T ∗ O ∗ F) ?_)
  · unfold supply
    iintro ⟨W,⟨S,B⟩,F⟩
    have div := slice.split (γ := γ) (a := f.base) (g := g) cells (old :: suffix)
    rw [slice] at div
    ihave ⟨H,X,T⟩ := div $$ S
    unfold output a T O
    iframe
  intro e m word
  iintro ⟨W,⟨%facts,Q⟩,X,T,O,F⟩
  obtain ⟨rfl,rfl,born,live⟩ := facts
  simp only [resume,List.append_nil]
  have outside : f.site.outside a := .inl (V.borrowed live)
  have enough : m.blocks.size + budget ops ≤ 2^31 := by rw [born.size]; exact room
  iapply Trace.run (k := .leave :: k) (g := g) (h := g) (R := iprop(T ∗ O ∗ F))
    spec d live born.scopes outside ordinary legal enough ?_ $$ [$W $Q $X $T $O $F]
  intro mid active changes
  have sc := changes.scopes.trans born.scopes
  let replies := answers cells.length ops
  let stack := replies.foldl record vs
  let value := replies.foldl current old
  have leave : To p (.live (.leave :: k) stack mid)
      (.live (.destroy "" (.loc f.site.loc) :: .expire :: k) stack mid) := by
    refine Segment.one ?_ rfl
    change [State.live (cleanupCode mid ++ k) stack mid] = _
    rw [cleanupCode,schedule fresh sc active]
    rfl
  apply leave.wp
  refine spec.destroy f.site γ g cells.length _ mid (.expire :: k) stack active hist post
    iprop(output a g value γ ∗ T ∗ O ∗ F) ?_
  intro e out events
  iintro ⟨W,⟨%data,%facts,D⟩,X,T,O,F⟩
  obtain ⟨rfl,rfl,gone,len,_⟩ := facts
  have paid := effects fresh born changes gone
  have returnedRange := paid.range range
  have transport : heap γ out ⊢ heap γ out.leave := by
    refine heap.transport ?_ returnedRange.runtime
    rw [finish fresh sc gone]
    exact fun _ _ h => h
  have expire : To p (.live (.expire :: k) stack out)
      (.live k stack out.leave) := Segment.one rfl rfl
  have close := next .fall out.leave []
  simp only [resume,List.append_nil] at close ⊢
  iapply expire.wp close $$ [W D X T O F]
  ihave W := transport $$ W
  iframe W F
  unfold returned supply
  iexists data
  isplitr [D X T O]
  · ipureintro
    exact ⟨rfl,rfl,len,paid,returnedRange⟩
  iframe O
  have joined := slice.join (a := f.base) (g := g) (γ := γ) data (value :: suffix)
  rw [len,slice] at joined
  iapply joined $$ [D X T]
  simp only [Fresh.site,output,a,T]
  iframe

end Theseus.Tests.QueueEndpoint

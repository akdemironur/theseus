import Accumulator
import OwnerDestroy
import Shift

/-! Instantiate a single transport theorem with two independent source
    proofs. The body obligations are stated over native machine edges.
    The shifted caller suffix occurs only in the target. -/
noncomputable section
namespace TransportSource
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Framework.Transport
open Theseus.CoreLife (outgoing)
open Theseus.Library
open ShiftTest (a b)
open Iris Iris.BI
local bi (IProp CppGF)

variable {dst : Program} {m : Memory} {s : Accumulator.Site} {n : Int}
  {u : Unique.Site} {h : Unique.Holding} {region : State → Prop}

/-- Instantiate the already verified A implementation with an empty
    caller suffix. Neither the operation nor its resources use BA. -/
theorem localA (γ : GName) (i : Info) (vs : Stack)
    (ready : Accumulator.Ready m s n) (range : Accumulator.Bound n)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Local γ Pair.a [.invoke i Accumulator.advanceDef.key [0]] (.ptr s.loc :: vs) m
      (Accumulator.own γ s n) vs (.value (Accumulator.response n)) (Accumulator.after m s n)
      [] (Accumulator.own γ s (Accumulator.next n)) 1 :=
  ⟨.value _,Accumulator.advance i vs [] ready range (fun _ _ => rfl) room,
    Accumulator.update γ ready,(Accumulator.changed ready).size⟩

abbrev disposed (m : Memory) (u : Unique.Site) (h : Unique.Holding) :=
  OwnerDestroy.finished m u (Unique.targetOf h)

abbrev entry (u : Unique.Site) : Word :=
  [.entered ⟨u.loc,0,OwnerDestroy.dropB.call.key⟩]

theorem localB (γ : GName) (vs : Stack)
    (ready : OwnerDestroy.Ready m u (Unique.targetOf h))
    (room : m.blocks.size + 1 ≤ 2^31) :
    Local γ Pair.b [.destroy OwnerDestroy.dropB.call.key (.loc u.loc)] vs m
      (tickets γ (OwnerDestroy.resources u h)) vs .fall (disposed m u h)
      (entry u) iprop(emp) 1 := by
  refine ⟨.fall,(ready.invoke room).trans ready.teardown,?_,ready.retired.size⟩
  iintro H
  imod OwnerDestroy.retire ready.supports ready.retired $$ H with W
  imodintro
  iframe

private theorem directB (support : OwnerDestroy.Ready m u (Unique.targetOf h)) :
    Library.Method.Direct m u.loc ((OwnerDestroy.cell u).header .live) b.owner := by
  -- The runtime premise comes from agreement with the member ticket.
  exact ⟨support.nz,support.header,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,support.field.runtime⟩

def sourceA (m : Memory) (s : Accumulator.Site) (i : Info) (vs : Stack) :=
  State.live [.invoke i Accumulator.advanceDef.key [0]] (.ptr s.loc :: vs) m

def sourceB (m : Memory) (u : Unique.Site) (vs : Stack) :=
  State.live [.destroy OwnerDestroy.dropB.call.key (.loc u.loc)] vs m

theorem exactA (move : a.Checked Pair.a dst ShiftTest.advance 0 1 1 6)
    (γ : GName) (i : Info) (vs : Stack) (k : Code)
    (ready : Accumulator.Ready m s n) (range : Accumulator.Bound n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31)
    (enters : ∀ t ∈ outgoing Pair.a (sourceA m s i vs), region t)
    (closed : Closed Pair.a region) (body : Embeds a.action k Pair.a dst region) :
    Rule γ dst (.live (.invoke i ShiftTest.aShifted.key [0] :: k)
        (.ptr s.loc :: vs) (a.action.memory m)) (a.action.memory m)
      (Accumulator.own γ s n) k vs
      (exactPost (a.action.memory m) (.value (Accumulator.response n))
        (a.action.memory (Accumulator.after m s n)) []
        (Accumulator.own γ s (Accumulator.next n)) 1) :=
  method (localA γ i vs ready range room) move.toRealization
    (.invoke i vs rfl ordinary) rfl ready.direct rfl room enters closed body

theorem exactB (move : b.Checked Pair.b dst ShiftTest.destroy 0 1 3 15)
    (γ : GName) (vs : Stack) (k : Code)
    (ready : OwnerDestroy.Ready m u (Unique.targetOf h))
    (room : m.blocks.size + 1 ≤ 2^31)
    (enters : ∀ t ∈ outgoing Pair.b (sourceB m u vs), region t)
    (closed : Closed Pair.b region) (body : Embeds b.action k Pair.b dst region) :
    Rule γ dst (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) :: k)
        vs (b.action.memory m)) (b.action.memory m)
      (tickets γ (OwnerDestroy.resources u h)) k vs
      (exactPost (b.action.memory m) .fall (b.action.memory (disposed m u h))
        (entry u) iprop(emp) 1) :=
  method (localB γ vs ready room) move.toRealization
    (.destroy vs rfl rfl rfl rfl rfl rfl rfl) rfl (directB ready) rfl room enters closed body

/-- Physical frame facts are stated at the target address, independently
    of which cells changed in the implementation. -/
private theorem dead (x : Action) {j : Nat} (empty : m.blocks[j]? = some none) :
    (x.memory m).blocks[j]? = some none := by
  simp [Action.memory,Array.getElem?_map,empty]

private theorem unchanged (x : Action) {j : Nat} {out : Memory}
    (same : out.blocks[j]? = m.blocks[j]?) :
    (x.memory out).blocks[j]? = (x.memory m).blocks[j]? := by
  simp [Action.memory,Array.getElem?_map,same]

theorem changes (x : Action) {out : Memory} {cost : Nat} {writes : Nat → Prop}
    (c : Changes m out cost writes) :
    Changes (x.memory m) (x.memory out) cost writes := by
  refine ⟨c.scopes,by rw [x.size,x.size,c.size],?_,?_,?_,?_⟩
  · intro j lo hi
    rw [x.size] at lo hi
    exact dead x (c.retired _ lo hi)
  · intro j expired
    have prev : m.blocks[j]? = some none := by
      simp only [Action.memory,Array.getElem?_map] at expired
      cases eq : m.blocks[j]? with
      | none => simp [eq] at expired
      | some ob => cases ob <;> simp_all
    exact dead x (c.dead j prev)
  · intro j block current
    obtain ⟨old,found,rfl⟩ := Action.origin current
    obtain ⟨cells,stored⟩ := c.shape _ _ found
    exact ⟨cells,Action.present stored⟩
  · intro j lt keep
    rw [x.size] at lt
    exact unchanged x (c.same _ lt keep)

theorem destroyed (x : Action) {out : Memory} {q : Unique.Point}
    (d : Unique.Destroyed u q m out) :
    Unique.Destroyed u q (x.memory m) (x.memory out) := by
  refine ⟨d.scopes,d.runtime,by rw [x.size,x.size,d.size],?_,
    fun j active => dead x (d.expired j active),?_⟩
  · rw [x.size]
    exact dead x d.retired
  · intro j lt keep
    rw [x.size] at lt
    exact unchanged x (d.other _ lt keep)

def headerA (s : Accumulator.Site) : Block :=
  {s.header with fields := [⟨ShiftTest.aMapped.field.id,false,some s.field,0⟩]}

structure SupportsA (m : Memory) (s : Accumulator.Site) : Prop where
  direct : Library.Method.Direct m s.loc (headerA s) ShiftTest.aMapped.layout.owner
  before : s.root < s.member
  member : ∃ cells, m.blocks[s.member]? = some (some (s.image cells))

theorem supportA (support : Accumulator.Supports m s) : SupportsA (a.action.memory m) s := by
  obtain ⟨cells,present⟩ := support.member
  exact ⟨a.action.direct support.direct,support.before,cells,Action.present present⟩

def viewA : Accumulator.View Accumulator.Site :=
  {Accumulator.concrete with supports := SupportsA}

def headerB (u : Unique.Site) : Block :=
  let slot := {OwnerDestroy.cell u with fieldId := ShiftTest.bMapped.field.id}
  slot.header .live

structure SupportsB (m : Memory) (u : Unique.Site) (q : Unique.Point) : Prop where
  nz : u.root ≠ 0
  before : u.root < u.member
  header : m.blocks[u.root]? = some (some (headerB u))
  member : ∃ v, m.blocks[u.member]? = some (some (u.block v))
  target : Unique.Target m q

theorem supportB {q : Unique.Point} (support : OwnerDestroy.Supports m u q) :
    SupportsB (b.action.memory m) u q := by
  obtain ⟨v,present⟩ := support.member
  refine ⟨support.nz,support.before,Action.present support.header,⟨v,Action.present present⟩,?_⟩
  cases q with
  | none => trivial
  | some j =>
    obtain ⟨block,allocation,plain⟩ := support.target
    have stored := Action.present (a := b.action) allocation.present
    rw [Action.outside (by rw [allocation.ty]; simp)] at stored
    exact ⟨block,{allocation with present := stored},plain⟩

theorem publicA (move : a.Checked Pair.a dst ShiftTest.advance 0 1 1 6)
    (γ : GName) (i : Info) (vs : Stack) (k : Code)
    (support : Accumulator.Supports m s) (range : Accumulator.Bound n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31)
    (enters : Accumulator.Ready m s n →
      ∀ t ∈ outgoing Pair.a (sourceA m s i vs), region t)
    (closed : Closed Pair.a region) (body : Embeds a.action k Pair.a dst region) :
    Rule γ dst (.live (.invoke i ShiftTest.aShifted.key [0] :: k)
        (.ptr s.loc :: vs) (a.action.memory m)) (a.action.memory m)
      (Accumulator.own γ s n) k vs
      (Accumulator.result viewA γ (a.action.memory m) s (Accumulator.next n)
        (Accumulator.response n) (fun j => n ≠ 10 ∧ j = s.member)) := by
  have read : heap γ (a.action.memory m) ∗ Accumulator.own γ s n ⊢
      ⌜Accumulator.Ready m s n⌝ := by
    rw [a.action.heap_eq]
    exact support.read
  apply Rule.inspect read
  intro ready
  refine Rule.consequence (exactA move γ i vs k ready range ordinary room (enters ready) closed body)
    (by iintro H; iexact H) ?_
  intro e out ev
  dsimp only [exactPost,Accumulator.result,viewA,Accumulator.concrete]
  iintro ⟨%result,H⟩
  iframe H
  ipureintro
  rcases result with ⟨rfl,rfl,rfl,_⟩
  have change := Accumulator.changed ready
  have next := support.preserve change (fun w => Nat.ne_of_lt support.before w.2)
  exact ⟨rfl,rfl,Accumulator.next_bound range,supportA next,changes a.action change⟩

theorem publicB (move : b.Checked Pair.b dst ShiftTest.destroy 0 1 3 15)
    (γ : GName) (vs : Stack) (k : Code)
    (support : OwnerDestroy.Supports m u (Unique.targetOf h))
    (room : m.blocks.size + 1 ≤ 2^31)
    (enters : OwnerDestroy.Ready m u (Unique.targetOf h) →
      ∀ t ∈ outgoing Pair.b (sourceB m u vs), region t)
    (closed : Closed Pair.b region) (body : Embeds b.action k Pair.b dst region) :
    Rule γ dst (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) :: k)
        vs (b.action.memory m)) (b.action.memory m)
      (tickets γ (OwnerDestroy.resources u h)) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = entry u ∧
        Unique.Destroyed u (Unique.targetOf h) (b.action.memory m) out⌝)) := by
  have read : heap γ (b.action.memory m) ∗ tickets γ (OwnerDestroy.resources u h) ⊢
      ⌜OwnerDestroy.Ready m u (Unique.targetOf h)⌝ := by
    rw [b.action.heap_eq]
    exact support.read
  apply Rule.inspect read
  intro ready
  refine Rule.consequence (exactB move γ vs k ready room (enters ready) closed body)
    (by iintro H; iexact H) ?_
  intro e out ev
  dsimp only [exactPost]
  iintro ⟨%result,-⟩
  ipureintro
  rcases result with ⟨rfl,rfl,rfl,_⟩
  exact ⟨rfl,rfl,destroyed b.action ready.retired⟩

/-- A may be live in the store mapped for B. In particular, equal local
    field spellings in A and B do not authorize changing an A field. -/
theorem outsideB (support : Accumulator.Supports m s) :
    Accumulator.Supports (b.action.memory m) s := by
  obtain ⟨cells,present⟩ := support.member
  have direct := Action.present (a := b.action) support.direct.present
  rw [Action.outside (by change some (Ty.record a.owner) ≠ some (.record b.owner); decide)] at direct
  refine ⟨support.direct.transport (direct.trans support.direct.present.symm)
    support.direct.runtime,support.before,cells,?_⟩
  exact Action.present present

private theorem apart {q : Unique.Point} {j : Nat}
    (left : Accumulator.Supports m s) (right : SupportsB m u q)
    (owned : j = s.root ∨ j = s.member) : ¬ (u.ownsBlock j ∨ q = some j) := by
  obtain ⟨cells,field⟩ := left.member
  obtain ⟨ptr,member⟩ := right.member
  have physical : ∃ block, m.blocks[j]? = some (some block) ∧
      (block.ty = some (.record Accumulator.cls) ∨ block.ty = some .int) ∧
      (block.storage = .auto ∨ block.storage = .member) := by
    rcases owned with rfl|rfl
    · exact ⟨_,left.direct.present,.inl rfl,.inl rfl⟩
    · exact ⟨_,field,.inr rfl,.inr rfl⟩
  obtain ⟨block,present,ty,storage⟩ := physical
  rintro ((rfl|rfl)|allocated)
  · cases Option.some.inj (Option.some.inj (present.symm.trans right.header))
    change some (Ty.record b.owner) = some (.record Accumulator.cls) ∨
      some (Ty.record b.owner) = some .int at ty
    exact (by decide : ¬ (some (Ty.record b.owner) = some (.record Accumulator.cls) ∨
      some (Ty.record b.owner) = some .int)) ty
  · cases Option.some.inj (Option.some.inj (present.symm.trans member))
    change some (Ty.ptr .int) = some (.record Accumulator.cls) ∨
      some (Ty.ptr .int) = some .int at ty
    simp at ty
  · subst q
    obtain ⟨_,allocation,_⟩ := right.target
    cases Option.some.inj (Option.some.inj (present.symm.trans allocation.present))
    rw [allocation.storage] at storage
    simp at storage

theorem resumeA {out : Memory} {q : Unique.Point}
    (left : Accumulator.Supports m s) (right : SupportsB m u q)
    (gone : Unique.Destroyed u q m out) : Accumulator.Supports out s := by
  obtain ⟨cells,field⟩ := left.member
  have bound : s.member < m.blocks.size := (Array.getElem?_eq_some_iff.mp field).choose
  have root := gone.other s.root (Nat.lt_trans left.before bound) (apart left right (.inl rfl))
  have same := gone.other s.member bound (apart left right (.inr rfl))
  exact ⟨left.direct.transport root gone.runtime,left.before,cells,same.trans field⟩

theorem framedB (move : b.Checked Pair.b dst ShiftTest.destroy 0 1 3 15)
    (γ : GName) (vs : Stack) (k : Code) (n : Int)
    (left : Accumulator.Supports m s) (right : OwnerDestroy.Supports m u (Unique.targetOf h))
    (room : m.blocks.size + 1 ≤ 2^31)
    (enters : OwnerDestroy.Ready m u (Unique.targetOf h) →
      ∀ t ∈ outgoing Pair.b (sourceB m u vs), region t)
    (closed : Closed Pair.b region) (body : Embeds b.action k Pair.b dst region) :
    Rule γ dst (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) :: k)
        vs (b.action.memory m)) (b.action.memory m)
      iprop(tickets γ (OwnerDestroy.resources u h) ∗ Accumulator.own γ s n) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = entry u ∧
        Unique.Destroyed u (Unique.targetOf h) (b.action.memory m) out ∧
        Accumulator.Supports out s⌝ ∗ Accumulator.own γ s n)) := by
  have rule := (publicB move γ vs k right room enters closed body).frame (Accumulator.own γ s n)
  refine Rule.consequence rule (by iintro H; iexact H) ?_
  intro e out events
  iintro ⟨%post,A⟩
  iframe A
  ipureintro
  exact ⟨post.1,post.2.1,post.2.2,resumeA (outsideB left) (supportB right) post.2.2⟩

/-- AB is a header. Check the unshifted interface there and extend it
    to an executable only when its Header.Linked witness is available. -/
def getAB := cpp_select% (Framework.select Pair.ab_declarations
  (.method "Accumulator" "get") (some "int () const noexcept"))

def fieldAB := cpp_select% (Framework.field Pair.ab_declarations "Accumulator" "value")

theorem unshifted :
    getAB.key = Accumulator.getDef.key ∧ getAB.fn = Accumulator.getDef.fn ∧
    fieldAB.layout.record = Accumulator.valueDef.layout.record ∧
    fieldAB.field = Accumulator.valueDef.field ∧ fieldAB.slot = 0 ∧
    Pair.ab.funcs[2]? = some getAB.fn ∧ Pair.ab.records[0]? = some fieldAB.layout.record ∧
    Pair.b.funcs.find? (·.name == getAB.key) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem observer {p : Program}
    (found : p.funcs.find? (·.name == getAB.key) = some getAB.fn) :
    Accumulator.Get p getAB.key Accumulator.concrete := by
  intro γ m s n i k vs sup range ordinary room
  change Accumulator.Supports m s at sup
  dsimp only [Accumulator.concrete]
  apply Rule.inspect sup.read
  intro ready
  have read : Eval p Accumulator.getExpr (Accumulator.inside m s) (.num n)
      (Accumulator.inside m s) :=
    eval_read (Eval.member (ready.direct.self trivial) ready.field)
      (Library.Method.slot ready.slot) (by simp)
  have path : To p (.live (.invoke i getAB.key [0] :: k) (.ptr s.loc :: vs) m)
      (.live k (.num n :: vs) (Library.Method.padded m 1)) :=
    Library.Method.observe (arg := .none) (result := .int) ready.direct
      (.inl rfl) trivial rfl found read i [0] _ vs k rfl ordinary room
  refine Rule.lift (exit := .value (.num n)) (out := Library.Method.padded m 1) path ?_
  dsimp only [Accumulator.result]
  iintro ⟨W,A⟩
  imodintro
  iframe A
  isplitl [W]
  · iapply heap.transport (out := Library.Method.padded m 1) _ ready.direct.runtime $$ W
    intro j block hb
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb
  ipureintro
  have kept := Changes.holes m 1 (fun _ => False)
  exact ⟨rfl,rfl,range,sup.preserve kept id,kept⟩

theorem observerAB : Accumulator.Get Pair.ab getAB.key Accumulator.concrete :=
  observer getAB.found

theorem getLinked {p : Program} (link : Header.Linked Pair.ab p) :
    Accumulator.Get p getAB.key Accumulator.concrete :=
  observer (link.function getAB.found)

/-- The target caller resumes at a method absent from the source B
    function table. The two private receiver slots and the single destructor
    event are visible, along with both intermediate frame statements. -/
theorem destroyThenGet (move : b.Checked Pair.b dst ShiftTest.destroy 0 1 3 15)
    (get : Accumulator.Get dst getAB.key Accumulator.concrete)
    (γ : GName) (i : Info) (k : Code) (vs : Stack)
    (left : Accumulator.Supports m s) (right : OwnerDestroy.Supports m u (Unique.targetOf h))
    (bound : Accumulator.Bound n) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 2 ≤ 2^31)
    (enters : OwnerDestroy.Ready m u (Unique.targetOf h) →
      ∀ t ∈ outgoing Pair.b (sourceB m u (.ptr s.loc :: vs)), region t)
    (closed : Closed Pair.b region)
    (body : Embeds b.action (.invoke i getAB.key [0] :: k) Pair.b dst region) :
    Rule γ dst (.live (.destroy ShiftTest.bShifted.key (.loc u.loc) ::
      .invoke i getAB.key [0] :: k) (.ptr s.loc :: vs) (b.action.memory m)) (b.action.memory m)
      iprop(tickets γ (OwnerDestroy.resources u h) ∗ Accumulator.own γ s n) k vs
      (fun e out ev => iprop(⌜e = .value (.num n) ∧ ev = entry u ∧ Accumulator.Supports out s ∧
        out.blocks.size = (b.action.memory m).blocks.size + 2 ∧
        ∃ mid, Unique.Destroyed u (Unique.targetOf h) (b.action.memory m) mid ∧
          Changes mid out 1 (fun _ => False)⌝ ∗ Accumulator.own γ s n)) := by
  intro hist post R nextCall
  apply framedB move γ (.ptr s.loc :: vs) (.invoke i getAB.key [0] :: k)
    n left right (by omega) enters closed body hist post R
  intro first mid word
  iintro ⟨W,⟨%before,A⟩,F⟩
  rcases before with ⟨rfl,rfl,gone,alive⟩
  have available : mid.blocks.size + 1 ≤ 2^31 := by
    rw [gone.size,b.action.size]
    exact room
  have read := get γ mid s n i k vs alive bound ordinary available
  dsimp only [Accumulator.concrete] at read
  dsimp only [resume]
  iapply read (hist ++ entry u) post R (fun e out ev => by
    dsimp only [Accumulator.result]
    iintro ⟨W,⟨%after,A⟩,F⟩
    rcases after with ⟨rfl,rfl,_,supported,change⟩
    rw [List.append_nil]
    iapply nextCall (.value (.num n)) out (entry u)
    dsimp only
    iframe W F A
    ipureintro
    exact ⟨rfl,rfl,supported,by rw [change.size,gone.size],mid,gone,change⟩) $$ [$W $A $F]

#print axioms localA
#print axioms localB
#print axioms exactA
#print axioms exactB
#print axioms supportA
#print axioms supportB
#print axioms publicA
#print axioms publicB
#print axioms outsideB
#print axioms resumeA
#print axioms framedB
#print axioms unshifted
#print axioms observerAB
#print axioms getLinked
#print axioms destroyThenGet

end TransportSource

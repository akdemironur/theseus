import MixedList
import MixedHeader
import Theseus.Applications.Mixed.ClassProviders
import Theseus.Applications.ChainAPI
import Theseus.Applications.OwnerEnd
import Theseus.Framework.Shift
import Theseus.Library.Execution
import Theseus.Logic.Normal

/-! Realize the mixed client separately. The first header is a prefix.
The second header has a relocated field. Reuse its indexed ticket laws
through the field permutation and prove the machine effects from the
actual aggregate definitions. -/
noncomputable section
namespace Theseus.Tests.MixedLink
open Logic Logic.Indexed Library Library.Unique Framework Framework.Automatic
open Iris Iris.BI MixedSource
local bi (IProp CppGF)

theorem aggregate : Header.Linked header program := by
  constructor <;> first | rfl | decide

theorem chain : Header.Linked IntList.library program := by
  constructor <;> first | rfl | decide

theorem closure :
    header.funcs.length = 16 ∧ (program.funcs.drop 16).map Func.name = ["main"] ∧
    program.records = header.records ∧ program.constantFns = header.constantFns ∧
    program_declarations.files = header_declarations.files := ⟨rfl,rfl,rfl,rfl,rfl⟩

def key := (cpp_select% (Framework.layout header cls)).record.fields.head!.id
def shift : Transport.Action := (Transport.Shift.mk cls Applications.Owner.field key).action

theorem relocated : Applications.Owner.field = "d0" ∧ key = "d11" ∧
    shift.field key = Applications.Owner.field := ⟨rfl,rfl,rfl⟩

def site (s : Unique.Site) : OneField.Site := ⟨cls,s.id,key,s.root,s.member⟩

structure Live (m : Memory) (s : Unique.Site) : Prop where
  nz : s.root ≠ 0
  before : s.root < s.member
  header : m.blocks[s.root]? = some (some ((site s).header .live))
  member : ∃ v, m.blocks[s.member]? = some (some (s.block v))

variable {m out : Memory} {s : Unique.Site} {q : Point} {f : Fresh} {γ : GName}

theorem Live.original (l : Live m s) : Unique.Layout (shift.memory m) s := by
  obtain ⟨v,member⟩ := l.member
  exact ⟨l.nz,l.before,Transport.Action.present (a := shift) l.header,
    v,Transport.Action.present (a := shift) member⟩

theorem target (t : Target m q) : Target (shift.memory m) q := by
  cases q with
  | none => trivial
  | some j =>
    obtain ⟨b,a,plain⟩ := t
    have h := Transport.Action.present (a := shift) a.present
    rw [Transport.Action.outside (by rw [a.ty]; intro e; cases e)] at h
    exact ⟨b,⟨a.nz,h,a.storage,a.ty,a.extent⟩,plain⟩

def view : Unique.View where
  live := Live
  hold := handle
  address := by
    intro m s h
    simp [Memory.address,Memory.element,Memory.storageAt,Site.loc,h.nz,h.header,
      OneField.Site.header,Bind.bind,Except.bind,Pure.pure,Except.pure]
  bound := by
    intro m s h
    exact ⟨by rw [← shift.size]; exact h.original.bound,h.before⟩
  present := by
    intro m s j h own
    rcases own with rfl|rfl
    · exact ⟨_,h.header⟩
    obtain ⟨_,present⟩ := h.member
    exact ⟨_,present⟩
  active := fun l => ⟨_,l.header,rfl⟩
  distinct := handle.exclusive
  frame := by
    intro m out s l same
    obtain ⟨v,present⟩ := l.member
    exact ⟨l.nz,l.before,(same _ (.inl rfl)).trans l.header,
      v,(same _ (.inr rfl)).trans present⟩
  outside := fun l h => l.original.outside (target h)
  separate := fun l r => l.original.separate r.original

theorem inspect (l : Live m s) (t : Target m q) :
    heap γ m ∗ handle γ s q ⊢ ⌜ScalarMember.Live m (site s) (.ptr .int)
      (.ptr (baseAddress q))⌝ := by
  have check := handle.ready (γ := γ) l.original (target t)
  rw [shift.heap_eq] at check
  rw [← Applications.Owner.addressValue]
  iintro H
  ihave %ok := check $$ H
  ipureintro
  obtain ⟨v,present⟩ := l.member
  have same : m.blocks[s.member]? = (shift.memory m).blocks[s.member]? :=
    present.trans (Transport.Action.present (a := shift) present).symm
  exact ⟨l.nz,l.before,l.header,ok.cell.transport same ok.runtime⟩

theorem query (h : ScalarMember.Live m (site s) (.ptr .int) (.ptr (baseAddress q))) :
    FieldEffect program getName s.loc [] m m (ptr q) 1 := by
  have member : MemberSlot m s.loc s.field cls key ((site s).header .live)
      (s.image q) 0 (.ptr .int) (.ptr (baseAddress q)) := by
    refine ⟨⟨h.root,h.header,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,h.cell.runtime⟩,
      ⟨_,rfl,rfl⟩,?_⟩
    rw [← Applications.Owner.addressValue] at h ⊢
    exact h.cell
  rw [Applications.Owner.addressValue]
  cpp_fields aggregate [member]

theorem observe : Get program view := by
  intro γ m s q k vs ordinary l t room
  apply OrdinaryEffect.inspect (inspect l t)
  intro h
  apply OrdinaryEffect.unchanged (FieldEffect.ordinary (query h)) ordinary room h.cell.runtime
  dsimp only [Unique.observed,view]
  cpp_gather
  exact ⟨rfl,rfl,view.frame l (fun _ own => Object.holes_at (view.in_bounds l own) 1),
    t.transport (fun _ _ lt => Object.holes_at lt 1),Applications.Owner.same m 1⟩

theorem destroy : Destroy program view := by
  intro γ m s h k vs valid room
  have l : Live m s := valid.1
  have read : heap γ m ∗ view.own γ s h ⊢
      ⌜ScalarMember.Live m (site s) (.ptr .int) (.ptr (baseAddress (targetOf h)))⌝ := by
    dsimp only [Unique.View.own,view]
    iintro ⟨W,H,-⟩
    iapply inspect l valid.2 $$ [$W $H]
  apply Rule.inspect read
  intro source
  have t := Applications.Owner.validTarget valid.2
  have covers : Covers m (record s (targetOf h)) s.ownsBlock :=
    fun k e ok inside => record.covers l.original k e ((shift.valid _ _ _).mpr ok) inside
  have full := covers.append (payload.covers (h := h) valid.2)
  have gone := source.discharge t
  apply Expired.revoke (gone := gone) (rt := source.cell.runtime) (covers := full)
  · apply ScalarMember.finalizer ((cpp_select% (definition header dtorName)).link aggregate)
      source t rfl rfl rfl room
    have cell := source.enter
    have active := source.retained t
    repeat' cpp_field_step
  · dsimp only [Unique.View.own,view,handle]
    exact (sep_mono_right payload.asset.2).trans (tickets.append _ _).2
  · cpp_gather
    refine ⟨rfl,rfl,gone.scopes,gone.runtime source.cell.runtime,gone.size,?_,
      gone.expired,gone.other⟩
    exact gone.holes _ (Nat.le_refl _) (by rw [gone.size]; omega)

def place (f : Fresh) : Destination :=
  ⟨cls,f.id,key,dtorName,.int,f.bs.size,f.sc,f.rest⟩

def published (f : Fresh) (m : Memory) := (place f).published m (ptr none) 1

theorem created (r : (place f).Reserved m) :
    Created f m (published f m) 2 (fun _ => False) := by
  refine ⟨rfl,r.publishedRuntime _ _,(place f).publishedSize _ _ _,
    fun j lt ne _ => (place f).other lt ne,?_,by simp⟩
  intro j lo hi
  let tmp := (place f).published m (ptr none) 0
  apply (Changes.holes tmp 1 (fun _ => False)).retired _ _ hi
  rw [show tmp.blocks.size = _ from (place f).publishedSize _ _ _]
  omega

theorem rights (d : Pending f m) (r : (place f).Reserved m)
    (live : Live (published f m) (f.site m)) :
    heap γ m ∗ reservation γ f ⊢ |==> (heap γ (published f m) ∗ handle γ (f.site m) none) := by
  have post := created r
  have cell := (place f).publishedField m (ptr none) 1
  have ready : Ready (shift.memory (published f m)) (f.site m) none :=
    ⟨live.original,
      ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt d.bound),Transport.Action.present (a := shift) cell,
        Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,post.runtime⟩,trivial⟩
  have change := heap.exchange (γ := γ) d.covers (record.unique (q := none) live.original)
    (fun _ _ mem => (shift.valid _ _ _).mp (record.valid ready mem))
    (fun _ mem => (record.inside mem).imp_right (fun eq => Nat.le_of_eq eq.symm))
    (fun j lt ne => post.other j lt ne id) post.runtime
  unfold handle
  iintro ⟨W,R⟩
  ihave T := reservation.tickets $$ R
  iapply change $$ [$W $T]

theorem construct : Empty program view := by
  intro γ f m i k vs pending ty room
  have dest : (place f).Reserved m := ⟨pending.nz,pending.scopes,pending.root,pending.runtime⟩
  have live : Live (published f m) (f.site m) :=
    ⟨pending.nz,pending.bound,dest.publishedHeader _ _,ptr none,
      (place f).publishedField _ _ _⟩
  have path : (place f).Publish program emptyName i [] m m (ptr none) 1 k vs := by
    cpp_publish aggregate dest using Method.Arg.none spending 0
  apply framedUpdate (exit := .fall) path (rights pending dest live)
  · cpp_spatial
  · dsimp only [Unique.created,Unique.View.own,view,asset,targetOf,Option.map_none]
    cpp_gather
    exact ⟨rfl,rfl,created dest,live,trivial⟩

open Applications.Mixed

theorem owner :
    let w := (Owner.layout view).view
    (Class.table w).Destructor program ∧ Class.DefaultCtor program w ∧
      Class.Query program w Owner.target := by
  have h := (Owner.layout view).inclusion
  refine ⟨h.drop (Owner.discharge destroy),⟨?_⟩,⟨?_⟩⟩
  · intro i n id ty room
    apply h.introduce
    exact Owner.empty construct ty room
  · intro i l id pos arg a n _ room
    apply h.invoke
    exact Owner.get (s := ⟨a.id,a.root,a.model.1⟩) (h := a.model.2) (k := l)
      (i := ⟨.ptr Unique.ty,.prvalue,pos⟩) (l := ⟨Unique.ty,.lvalue,arg⟩) observe rfl rfl room

theorem complete : Complete program 42 := by
  obtain ⟨storage,start,change,test⟩ := Chains.laws (Applications.Nodes.implementation chain)
  obtain ⟨drop,acquire,look⟩ := owner
  exact MixedList.client ⟨storage.destroy,drop⟩ start acquire change test look

theorem safe : NormalResult program 42 := complete.verified.normal

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem reachable : OutcomeOf program (.normal 42) :=
  Execution.witness 800 (by decide +kernel)

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨complete.verified.only,fun eq => eq.symm ▸ reachable⟩

#print axioms MixedList.client
#print axioms safe
#print axioms exactResult

end Theseus.Tests.MixedLink

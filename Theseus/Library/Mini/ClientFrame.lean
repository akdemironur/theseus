import Theseus.Library.Mini.ClientSyntax
import Theseus.Library.Mini.Shared
import Theseus.Library.Mini.Create
import Theseus.Library.Mini.PushAPI
import Theseus.Library.Mini.RelocateAPI
import Theseus.Library.Mini.NoGrowth

/-! The caller depends on public views and call rules. Its frame names
the referents separately from the pointer saved across failed growth.
After successful growth that pointer's bits still occupy their slot,
but the caller will no longer dereference or compare them. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Views where
  v : View
  pv : PlanView
  lv : LocalView

structure Spec (p : Program) (c : Views) : Prop where
  locals : Locals p c.v c.lv c.pv
  counters : Counters p c.pv
  shared : Shared c.v c.pv
  bound : ∀ {s q m j}, c.v.live s q m → q.dynamic j → j < m.blocks.size
  construct : Constructor p c.v c.pv
  observe : Observers p c.v
  noGrowth : NoGrowth p c.v
  push : Push.Spec p c.v c.pv c.lv.borrow
  reserve : Reserve.Spec p c.v c.pv
  move : Relocate.Spec p c.v c.pv
  destroy : Destructor p c.v c.pv
  dropPlan : PlanDestructor p c.pv

structure Owners where
  site : Site
  first : Item
  second : Item

structure Saved where
  index : Nat
  pointer : Addr

def Saved.loc (h : Saved) : Addr := ⟨h.index,0⟩
def pending (id : String) : Block :=
  {storage := .auto, phase := .reserved, localDecl := some id, ty := some ptrTy,
   size := 1, fill := .uninit, cells := ∅}
def Saved.block (h : Saved) (id : String) : Block :=
  {pending id with phase := .live, cells := (pending id).cells.insert 0 (.ptr h.pointer)}

def Saved.rights (h : Saved) (γ : GName) :=
  iprop(owner γ h.index .auto ptrTy 1 ∗ cell γ h.loc 0 ptrTy .live (.ptr h.pointer))

def Owners.sources (d : Owners) (c : Views) (γ : GName) (r : Plan) :=
  iprop(c.lv.own γ r d.second ∗ c.lv.own γ r d.first)

def Owners.scope (d : Owners) (g : File) (r : Plan) : Scope :=
  {names := [(g.rhs,d.second.loc),(g.lhs,d.first.loc),(d.site.id,d.site.loc),(r.id,r.loc)]
   owned := [d.second.root,d.first.root,d.site.root,r.root]
   exits := [(trackedDtorName,.loc d.second.loc),(trackedDtorName,.loc d.first.loc),
     (dtorName,.loc d.site.loc),("",.loc r.loc)]}

def binding (sc : Scope) (id : String) (a : Addr) : Scope :=
  {sc with names := (id,a)::sc.names,owned := a.block::sc.owned}

def Owners.named (d : Owners) (g : File) (r : Plan) : Option Saved → Scope
  | none => d.scope g r
  | some h => binding (d.scope g r) g.keep h.loc

def Owners.cover (d : Owners) (q : State) (extra : Option Saved) (j : Nat) :=
  q.touches d.site j ∨ d.first.owns j ∨ d.second.owns j ∨ ∃ h ∈ extra, j = h.index

structure Frame (c : Views) (g : File) (d : Owners) (z : Option Saved) (q : State)
    (m : Memory) : Prop where
  ids : q.plan.id = g.plan ∧ d.site.id = g.vector
  order : q.plan.root+3 < d.site.root ∧ d.site.root+4 < d.first.root ∧
    d.first.root+2 < d.second.root ∧ d.second.root+2 < m.blocks.size
  outside : ∀ j, q.dynamic j → d.second.root+2 < j
  valid : c.v.live d.site q m
  plan : c.pv.live q.plan m
  first : c.lv.live m q.plan d.first g.lhs
  second : c.lv.live m q.plan d.second g.rhs
  saved : ∀ h ∈ z, d.second.root+2 < h.index ∧ ¬q.dynamic h.index ∧
    m.blocks[h.index]? = some (some (h.block g.keep))
  scopes : m.scopes = [d.named g q.plan z,{}]
  null : m.blocks[0]? = some none
  cover : ∀ j b, m.blocks[j]? = some (some b) → d.cover q z j

def Views.loan (c : Views) (γ : GName) (d : Owners) (q : State) (b : Budget) :=
  usingPlan c.v c.pv γ d.site q b

variable {c : Views} {g : File} {d : Owners} {z : Option Saved} {q : State} {m : Memory}

theorem Frame.first_safe (h : Frame c g d z q m) (j : Nat) (own : d.first.owns j) :
    ¬q.touches d.site j := by
  have order := h.order
  unfold Item.owns at own
  rintro ((site|dyn)|plan)
  · unfold Site.owns at site; omega
  · have := h.outside j dyn; omega
  · unfold Plan.owns at plan; omega

theorem Frame.second_safe (h : Frame c g d z q m) (j : Nat) (own : d.second.owns j) :
    ¬q.touches d.site j := by
  have order := h.order
  unfold Item.owns at own
  rintro ((site|dyn)|plan)
  · unfold Site.owns at site; omega
  · have := h.outside j dyn; omega
  · unfold Plan.owns at plan; omega

theorem Frame.pointer_safe (h : Frame c g d z q m) {x : Saved} (there : x ∈ z) :
    ¬q.touches d.site x.index := by
  have order := h.order
  obtain ⟨after,ne,_⟩ := h.saved x there
  rintro ((site|dyn)|plan)
  · unfold Site.owns at site; omega
  · exact ne dyn
  · unfold Plan.owns at plan; omega

end Theseus.Library.Mini.Caller

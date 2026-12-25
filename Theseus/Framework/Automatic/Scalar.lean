import Theseus.Framework.Automatic.Composition
import Theseus.Framework.Borrowed

/-! Automatic signed integers in a heterogeneous lexical scope. The table
retains the ownership token and the value separately. Reading borrows the
slot for one evaluation, and scope exit consumes both resources. -/

noncomputable section
namespace Theseus.Framework.Automatic.Scalar
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Item where
  id : String
  root : Nat
  value : Int

structure Valid (m : Memory) (a : Item) : Prop where
  live : ∃ b, m.blocks[a.root]? = some (some b) ∧ Library.ScalarExit.Simple b
  zero : m.blocks[0]? = some none
  runtime : m.constantFloor = none

theorem Valid.nonzero {m : Memory} {a : Item} (h : Valid m a) : a.root ≠ 0 := by
  obtain ⟨_,live,_⟩ := h.live
  intro eq
  rw [eq,h.zero] at live
  cases live

def resource (γ : GName) (a : Item) : Assertion := iprop(
  owner γ a.root .auto .int 1 ∗ integer γ ⟨a.root,0⟩ 0 a.value)

def table : Table Item where
  id := Item.id
  root := Item.root
  owned a := [a.root]
  dtor _ := none
  resource := resource
  valid := Valid
  cost _ := 0
  contains _ := .head _
  active h := by
    obtain ⟨b,live,ok⟩ := h.live
    exact ⟨b,live,ok.2.2.1⟩
  present h mem := by
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨b,live,_⟩ := h.live
    exact ⟨b,live⟩
  keep h same zero rt := by
    obtain ⟨b,live,ok⟩ := h.live
    exact ⟨⟨b,(same _ (.head _)).trans live,ok⟩,zero,rt⟩

theorem released {m : Memory} {a : Item} (h : Valid m a) :
    table.Step a m (Library.Dynamic.released m a.root) := by
  obtain ⟨b,live,_⟩ := h.live
  have size := Library.Dynamic.released_size (m := m) (j := a.root)
  refine ⟨rfl,size,(Library.Dynamic.released_other m (Ne.symm h.nonzero)).trans h.zero,
    h.runtime,?_,?_,fun _ _ hi => by rw [size] at hi; omega⟩
  · intro i _ outside
    exact Library.Dynamic.released_other m (fun eq => outside (List.mem_singleton.mpr eq))
  · intro i mem
    obtain rfl := List.mem_singleton.mp mem
    exact Library.Dynamic.released_at live

theorem revoke {m : Memory} {a : Item} {γ : GName} (h : Valid m a) :
    heap γ m ∗ resource γ a ⊢ |==> heap γ (Library.Dynamic.released m a.root) := by
  unfold resource
  iintro ⟨W,O,X⟩
  ihave %proof := owner_agreement $$ [$W $O]
  obtain ⟨b,alloc⟩ := proof
  have retire := retire_array (γ := γ) (xs := [a.value]) (g := 0) alloc
    (Library.Dynamic.released_at alloc.present) (fun _ => Library.Dynamic.released_other m) h.runtime
  have singleton : integer γ ⟨a.root,0⟩ 0 a.value ⊢ slice γ ⟨a.root,0⟩ 0 [a.value] := by
    simp only [slice]
    iintro C
    iframe
  ihave S := singleton $$ X
  iapply retire $$ [$W $O $S]

theorem discharge {p : Program} : table.Destructor p := by
  intro m γ k vs a h _
  change Valid m a at h
  obtain ⟨b,live,simple⟩ := h.live
  refine Rule.lift (out := Library.Dynamic.released m a.root) (exit := .fall)
    (Library.ScalarExit.destroy simple h.nonzero live) ?_
  change iprop(heap γ m ∗ resource γ a ⊢ _)
  iintro ⟨W,A⟩
  imod revoke h $$ [$W $A] with W
  imodintro
  iframe W
  ipureintro
  exact ⟨rfl,released h⟩

theorem declare {p : Program} {n : Nat} {id pos : String} {x : Int}
    (fit : Fits x) (room : n < 2^31) :
    table.Introduction p n (.seq [.decl ⟨id,.int,false⟩ (.lit ⟨.int,.prvalue,pos⟩ x)])
      ⟨id,n,x⟩ 1 := by
  intro m sc rest γ k scopes size zero rt _ _
  subst n
  let site := Indexed.Automatic.Site.mk id m.blocks sc rest
  let out := site.install (site.liveInt x)
  have nz : m.blocks.size ≠ 0 := Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp zero).choose
  have before : site.before = m := by
    simp only [site,Indexed.Automatic.Site.before,← scopes]
  have run := Indexed.Automatic.Site.declareInt (p := p) (s := site) (loc := pos) nz room fit k []
  have issue := Indexed.Automatic.Site.intIssue (γ := γ) (z := x) (s := site) nz (by rwa [before])
  rw [before] at run issue
  refine Rule.lift (exit := .fall) (out := out) run ?_
  iintro ⟨W,-⟩
  imod issue $$ W with ⟨W,O,X⟩
  imodintro
  unfold out
  iframe W
  isplitl []
  · ipureintro
    have runtime : out.constantFloor = none := by
      change site.before.constantFloor = none
      rwa [before]
    have count : out.blocks.size = m.blocks.size + 1 := Array.size_push _
    have same : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? := by
      intro j lt
      simp [out,site,Indexed.Automatic.Site.install,Array.getElem?_push,Nat.ne_of_lt lt]
    refine ⟨rfl,rfl,rfl,runtime,?_,count,fun j h _ => same j h,?_,?_⟩
    · intro a mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨⟨_,site.present _,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,
        (same 0 (Nat.pos_of_ne_zero nz)).trans zero,runtime⟩
    · rintro j ⟨a,mem,_⟩
      cases mem
    · intro j b ge alive
      have lt : j < out.blocks.size := (Array.getElem?_eq_some_iff.mp alive).choose
      exact ⟨_,.head _,List.mem_singleton.mpr (show j = m.blocks.size from by omega)⟩
  have take : slice γ site.addr 0 [x] ⊢ integer γ ⟨m.blocks.size,0⟩ 0 x := by
    simp only [slice,site,Indexed.Automatic.Site.addr]
    iintro ⟨X,-⟩
    iexact X
  ihave H := take $$ X
  simp only [Table.bundle,table,resource]
  iframe

theorem read {p : Program} {i l : Info} {n j : Nat} {id : String} {x : Int} :
    table.Operation p id ⟨id,j,x⟩ n (.cast i "LValueToRValue" (.var l id)) (.num x) ⟨id,j,x⟩ 0 := by
  intro m γ k vs h lookup _ _ rt _
  have access : heap γ m ∗ table.bundle γ [⟨id,j,x⟩] ⊢
      ⌜Eval p (.cast i "LValueToRValue" (.var l id)) m (.num x) m⌝ := by
    simp only [Table.bundle,table,resource]
    iintro ⟨W,⟨-,X⟩,-⟩
    ihave %fact := Indexed.agreement $$ [$W $X]
    obtain ⟨b,slot⟩ := fact
    ipureintro
    exact eval_read (Eval.var lookup) slot (by intro eq; cases eq)
  apply Rule.inspect access
  intro proof
  refine Rule.lift (out := m) (exit := .value (.num x)) (proof k vs) ?_
  unfold Table.localEffect
  iintro ⟨W,A⟩
  imodintro
  iframe W A
  ipureintro
  refine ⟨rfl,rfl,rfl,rt,?_,rfl,fun _ _ _ => rfl,fun _ owns => .inl owns,?_⟩
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact h
  · intro z b ge live
    exact False.elim (Nat.not_lt.mpr ge (Array.getElem?_eq_some_iff.mp live).choose)

end Theseus.Framework.Automatic.Scalar

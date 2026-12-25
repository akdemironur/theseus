import Theseus.Applications.Mixed.Owner
import Theseus.Framework.Automatic.Composition
import Theseus.Library.Unique.Declare

/-! Default construction and observation through the public owner
contract, before choosing any caller inventory or lexical order. -/
noncomputable section
namespace Theseus.Applications.Mixed.Owner
open Logic Logic.Indexed Library Library.Unique Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {m out : Memory} {f : Fresh} {n : Nat}
  {s : Site} {h : Holding} {i l k u : Info} {id : String}

theorem added (zero : f.bs[0]? = some none)
    (created : Created f f.destination out 2 (fun _ => False))
    (valid : V.valid out (f.site f.destination) none) :
    Patch (table V).book [] [⟨f.site f.destination,none⟩] f.before out 3 := by
  have size : f.destination.blocks.size = f.bs.size + 1 := Array.size_push _
  have same : ∀ j, j < f.bs.size → out.blocks[j]? = f.bs[j]? :=
    fun j lt => (created.other _ (by omega) (Nat.ne_of_lt lt) (fun h => h)).trans (f.prior lt)
  refine ⟨?_,?_,fun j lt _ => same j lt,?_,?_⟩
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨valid,(same 0 (Array.getElem?_eq_some_iff.mp zero).choose).trans zero⟩
  · rw [created.size,size]
    rfl
  · rintro j ⟨a,mem,_⟩
    cases mem
  intro j b lo live
  change f.bs.size ≤ j at lo
  have hi : j ≤ f.destination.blocks.size := Nat.le_of_not_gt fun gt => by
    cases live.symm.trans (created.retired _ gt (Array.getElem?_eq_some_iff.mp live).choose)
  refine ⟨_,.head _,owns.mpr (.inl ?_)⟩
  change j = f.bs.size ∨ j = f.destination.blocks.size
  omega

theorem empty (call : Empty p V) (type : i.ty = Unique.ty) (space : n+3 ≤ 2^31) :
    (table V).Introduction p n
      (.seq [.decl ⟨id,Unique.ty,false⟩ (.construct i emptyName [])])
      ⟨⟨id,n,n+1⟩,none⟩ 3 := by
  intro m sc rest γ k scopes size zero rt keep _
  subst n
  let f : Fresh := ⟨m.blocks,id,sc,rest⟩
  have eq : f.before = m := by simp only [Fresh.before,f,← scopes]
  have name : f.site f.destination = ⟨id,m.blocks.size,m.blocks.size+1⟩ := by
    simp [Fresh.site,Fresh.destination,f]
  have valid : f.before.constantFloor = none := by rw [eq]; exact rt
  have nz : f.bs.size ≠ 0 := Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp zero).choose
  have rule := call.declare (γ := γ) (f := f) (k := k) (vs := []) type nz valid space
  rw [eq] at rule
  refine Rule.consequence rule .rfl ?_
  intro e out ev
  rw [← name]
  dsimp only [created,Table.localEffect,Table.bundle]
  iintro ⟨%facts,A⟩
  obtain ⟨rfl,rfl,created,live⟩ := facts
  have patch := added (f := f) zero created live
  rw [eq] at patch
  have scheduled : f.scheduled = (table V).extend ⟨f.site f.destination,none⟩ sc := by
    simp only [Fresh.scheduled,Memory.schedule,Fresh.named,Fresh.loc,f,List.erase_cons_head,keep]
    rfl
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,by rw [created.scopes,scheduled],created.runtime,patch⟩
  dsimp only [table]
  iframe

theorem unchanged (zero : m.blocks[0]? = some none) (live : V.valid out s h)
    (post : Unique.Post m out 1 (fun _ => False) none) :
    Patch (table V).book [⟨s,h⟩] [⟨s,h⟩] m out 1 := by
  have prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? :=
    fun j lt => post.other j lt (fun h => h) (by simp)
  refine ⟨?_,post.size,fun j lt _ => prior j lt,fun _ w => .inl w,?_⟩
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨live,(prior 0 (Array.getElem?_eq_some_iff.mp zero).choose).trans zero⟩
  intro j b lo alive
  cases alive.symm.trans (post.retired j lo (Array.getElem?_eq_some_iff.mp alive).choose)

theorem get (call : Get p V) (ty : i.ty = .ptr Unique.ty) (cast : l.ty = Unique.ty)
    (space : n+1 ≤ 2^31) :
    (table V).Operation p id ⟨s,h⟩ n
      (.call u getName [.unary i "&" false (.cast l "NoOp" (.var k id))])
      (ptr (targetOf h)) ⟨s,h⟩ 1 := by
  intro m γ code stack valid loc size zero rt ordinary
  have ready : V.valid m s h := valid.1
  have receiver : Eval p (.unary i "&" false (.cast l "NoOp" (.var k id))) m (.ptr s.loc) m := by
    cases i
    cases ty
    cases l
    cases cast
    exact Object.addressOf (Eval.cast (Eval.var loc) (by decide) rfl) (V.address ready.1)
  have invoke := call γ m s (targetOf h) code stack ordinary ready.1 ready.2 (by rwa [size])
  refine Rule.consequence ((invoke.nullary (i := u) receiver).frame (asset γ h)) ?_ ?_
  · simp only [Table.bundle,table,Unique.View.own]
    iintro ⟨A,-⟩
    iexact A
  intro e out events
  dsimp only [Unique.observed,Table.localEffect,Table.bundle]
  iintro ⟨⟨%facts,H⟩,A⟩
  obtain ⟨rfl,rfl,live,target,post⟩ := facts
  have runtime : out.constantFloor = none := by
    simpa [Memory.constantFloor,post.scopes] using rt
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,post.scopes,runtime,unchanged zero ⟨live,target⟩ post⟩
  dsimp only [table,Unique.View.own]
  iframe

end Theseus.Applications.Mixed.Owner

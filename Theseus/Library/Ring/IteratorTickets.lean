import Theseus.Library.Ring.IteratorCleanup
import Theseus.Logic.Batch

/-! Issue and retire exactly five private iterator tickets. The owner
of the backing array and every span ticket can be framed unchanged. -/
noncomputable section
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def batch (f : IteratorResult) (a : Addr) (j : Nat) : Batch :=
  [(cellKey f.site.index,.cell 0 .ulong .live (.num j)),
   (cellKey f.site.parent,.cell 0 (.ptr (.record ringName)) .live (.ptr a)),
   (ownerKey f.root,.owner .auto (.record iteratorName) 1),
   (ownerKey f.start,.owner .member .ulong 1),
   (ownerKey (f.start+1),.owner .member (.ptr (.record ringName)) 1)]

variable {f : IteratorResult} {m out : Memory} {a : Addr} {j : Nat} {γ : GName}
  {k : Key} {e : Entry} {p : Program}

theorem batch_own :
    tickets γ (f.batch a j) ⊣⊢ Ring.position f.site γ a j ∗ f.storage γ := by
  simp only [batch,tickets,Ring.position,storage,owner,cell,site]
  constructor
  · iintro ⟨A,B,C,D,E,-⟩; iframe
  · iintro ⟨⟨A,B⟩,C,D,E⟩; iframe

theorem unique : ((f.batch a j).map Prod.fst).Nodup := by
  have lt := f.root_lt
  simp [batch,ownerKey,cellKey,site]
  omega

theorem mem :
    k ∈ (f.batch a j).map Prod.fst ↔
      f.owns k.1 ∧ k.2 ≤ 1 ∧ (k.1 = f.root → k.2 = 0) := by
  obtain ⟨x,i⟩ := k
  have lt := f.root_lt
  simp [batch,ownerKey,cellKey,site,owns]
  omega

theorem valid (nz : f.bs.size ≠ 0) (runtime : f.before.constantFloor = none)
    (entry : (k,e) ∈ f.batch a j) : Valid (f.after a j) k e := by
  have h := cursor (a := a) (j := j) nz runtime
  have holds (p : Key × Entry) (eq : (k,e) = p) (ok : Valid (f.after a j) p.1 p.2) :
      Valid (f.after a j) k e := by rw [← eq] at ok; exact ok
  simp only [batch,List.mem_cons,List.not_mem_nil,_root_.or_false] at entry
  rcases entry with h'|h'|h'|h'|h'
  all_goals apply holds _ h'
  · exact .element h.position
  · obtain ⟨_,slot⟩ := h.target
    exact .element slot
  · exact .allocation (b := f.rootBlock .live) ⟨f.root_nz nz,h.receiver.present,rfl,rfl,rfl⟩
  · exact .allocation (b := f.indexAt j true) ⟨f.start_nz,after_index,rfl,rfl,rfl⟩
  · exact .allocation (b := f.parentAt a true) ⟨Nat.succ_ne_zero _,after_parent,rfl,rfl,rfl⟩

theorem complete (h : Held f m) (ok : Valid m k e) (inside : f.owns k.1) :
    k ∈ (f.batch a j).map Prod.fst := by
  rw [mem]
  refine ⟨inside,?_⟩
  cases ok with
  | allocation h => exact ⟨Nat.zero_le _,fun _ => rfl⟩
  | @element x b g t ph v slot =>
    have pres := slot.present
    have ne : x.block ≠ f.root := by
      intro eq
      obtain ⟨_,root⟩ := h.root
      rw [eq,root] at pres
      cases Option.some.inj (Option.some.inj pres)
      have ty := slot.ty
      change some (Ty.record iteratorName) = some t at ty
      cases Option.some.inj ty
      have impossible := slot.shape
      cases v <;> simp [Shape,Memory.scalarElement] at impossible
    change f.owns x.block at inside
    refine ⟨?_,fun eq => (ne eq).elim⟩
    rcases inside with eq | eq | eq
    · exact (ne eq).elim
    · obtain ⟨_,index⟩ := h.index
      rw [eq,index] at pres
      cases Option.some.inj (Option.some.inj pres)
      exact slot.bound
    · obtain ⟨_,parent⟩ := h.parent
      rw [eq,parent] at pres
      cases Option.some.inj (Option.some.inj pres)
      exact slot.bound

theorem issue (nz : f.bs.size ≠ 0) (runtime : f.before.constantFloor = none)
    (same : out.blocks = (f.after a j).blocks) (rt : out.constantFloor = none) :
    heap γ f.before ⊢ |==> (heap γ out ∗ Ring.position f.site γ a j ∗ f.storage γ) := by
  have fresh : ∀ k e, Valid f.before k e → k ∉ (f.batch a j).map Prod.fst := by
    intro k e ok found
    obtain ⟨_,hb⟩ := ok.present
    have old : k.1 < f.bs.size := (Array.getElem?_eq_some_iff.mp hb).choose
    have new := (mem.mp found).1
    unfold owns root start at new
    omega
  have pres : ∀ k e, Valid f.before k e → Valid out k e := by
    intro k e ok
    obtain ⟨_,hb⟩ := ok.present
    have prior := (f.after_constructed a j).prior _ (Array.getElem?_eq_some_iff.mp hb).choose
    exact ok.transport (by rw [same]; exact prior) rt
  have entries : ∀ k e, (k,e) ∈ f.batch a j → Valid out k e := by
    intro k e found
    exact (valid nz runtime found).transport (by rw [same]) rt
  unfold heap
  iintro W
  imod Batch.issue unique entries fresh pres $$ W with ⟨W,H⟩
  imodintro
  iframe W
  iapply batch_own.1 $$ H

theorem release_tickets (h : Held f m) (d : f.Destroyed m out) (rt : out.constantFloor = none) :
    heap γ m ∗ Ring.position f.site γ a j ∗ f.storage γ ⊢ |==> heap γ out := by
  have pres : ∀ k e, Valid m k e → k ∉ (f.batch a j).map Prod.fst → Valid out k e := by
    intro k e ok keep
    exact ok.transport (d.same _ (fun inside => keep (complete h ok inside))) rt
  unfold heap
  iintro ⟨W,H⟩
  ihave T := batch_own.2 $$ H
  iapply Batch.retire pres $$ [$W $T]

theorem retire_spec : RetireIterator p iterator lifetime := by
  intro f γ m a j k vs h rt
  change Held f m at h
  obtain ⟨out,path,d⟩ := destroy (p := p) (k := k) (vs := vs) h
  refine Rule.lift (exit := .fall) (out := out) path ?_
  have runtime : out.constantFloor = none := by
    simp only [Memory.constantFloor,d.scopes]
    exact rt
  simp only [show iterator.own = Ring.position from rfl]
  iintro H
  imod release_tickets h d runtime $$ H with W
  imodintro
  iframe W
  ipureintro
  exact ⟨trivial,trivial,d⟩

end Theseus.Library.Ring.IteratorResult

import Theseus.Logic.Batch
import Theseus.Library.Queue.Representation

/-! The exact nine tickets for a queue object. The backing allocation
is retained by the caller. Each of the four scalar fields has a separate
allocation and element key, while the root has no scalar element. -/
noncomputable section
namespace Theseus.Library.Queue
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

def fieldTicket (s : Site) (q : Buffer Int) (f : Field) : Key × Entry :=
  (cellKey (f.addr s), .cell 0 f.ty .live (f.value s q))

def memberTicket (s : Site) (f : Field) : Key × Entry :=
  (ownerKey (f.addr s).block, .owner .member f.ty 1)

def recordTickets (s : Site) (q : Buffer Int) : Batch :=
  [fieldTicket s q .data,fieldTicket s q .capacity,fieldTicket s q .head,fieldTicket s q .count,
    (ownerKey s.root,.owner .auto ty 1),
    memberTicket s .data,memberTicket s .capacity,memberTicket s .head,memberTicket s .count]

variable {s : Site} {q : Buffer Int} {γ : GName} {m out : Memory} {k : Key} {e : Entry}

theorem recordTickets.own :
    tickets γ (recordTickets s q) ⊣⊢ fields γ s q ∗ storage γ s := by
  simp only [recordTickets,memberTicket,fieldTicket,tickets,fields,fieldOwn,storage,memberOwn,owner,cell]
  constructor
  · iintro ⟨A,B,C,D,E,F,G,H,I,-⟩; iframe
  · iintro ⟨⟨A,B,C,D⟩,E,F,G,H,I⟩; iframe

theorem recordTickets.unique : ((recordTickets s q).map Prod.fst).Nodup := by
  simp [recordTickets,fieldTicket,memberTicket,ownerKey,cellKey,Field.addr,Field.number]

theorem recordTickets.mem :
    k ∈ (recordTickets s q).map Prod.fst ↔
      s.ownsBlock k.1 ∧ k.2 ≤ 1 ∧ (k.1 = s.root → k.2 = 0) := by
  obtain ⟨j,i⟩ := k
  simp [recordTickets,fieldTicket,memberTicket,ownerKey,cellKey,Field.addr,Field.number,Site.ownsBlock]
  omega

private theorem Ready.member (h : Ready m s q) (f : Field) :
    Valid m (memberTicket s f).1 (memberTicket s f).2 :=
  .allocation (b := f.image s q)
    ⟨(h.fields f).nz,(h.fields f).present,rfl,rfl,rfl⟩

theorem recordTickets.valid (h : Ready m s q) (mem : (k,e) ∈ recordTickets s q) :
    Valid m k e := by
  have holds (p : Key × Entry) (eq : (k,e) = p) (ok : Valid m p.1 p.2) : Valid m k e :=
    by rw [← eq] at ok; exact ok
  simp only [recordTickets,List.mem_cons,List.not_mem_nil,_root_.or_false] at mem
  rcases mem with f|f|f|f|f|f|f|f|f
  all_goals apply holds _ f
  · exact .element (h.fields .data)
  · exact .element (h.fields .capacity)
  · exact .element (h.fields .head)
  · exact .element (h.fields .count)
  · exact .allocation (b := s.header) ⟨h.layout.nz,h.layout.header,rfl,rfl,rfl⟩
  · exact h.member .data
  · exact h.member .capacity
  · exact h.member .head
  · exact h.member .count

private theorem Layout.memberSize {a : Addr} {b : Block} (l : Layout m s)
    (inObject : s.ownsBlock a.block) (nonroot : a.block ≠ s.root)
    (present : m.blocks[a.block]? = some (some b)) : b.size = 1 := by
  obtain ⟨f,eq⟩ : ∃ f : Field, a.block = (f.addr s).block := by
    unfold Site.ownsBlock at inObject
    have : a.block = s.root + 1 ∨ a.block = s.root + 2 ∨
        a.block = s.root + 3 ∨ a.block = s.root + 4 := by omega
    rcases this with h|h|h|h
    · exact ⟨.data,h⟩
    · exact ⟨.capacity,h⟩
    · exact ⟨.head,h⟩
    · exact ⟨.count,h⟩
  obtain ⟨_,member⟩ := l.members f
  rw [eq] at present
  cases Option.some.inj (Option.some.inj (present.symm.trans member))
  rfl

theorem recordTickets.complete (l : Layout m s) (ok : Valid m k e) (inside : s.ownsBlock k.1) :
    k ∈ (recordTickets s q).map Prod.fst := by
  rw [recordTickets.mem]
  refine ⟨inside,?_⟩
  cases ok with
  | allocation h => exact ⟨Nat.zero_le _,fun _ => rfl⟩
  | @element a b g t ph v h =>
    have ne : a.block ≠ s.root := by
      intro eq
      have present := h.present
      rw [eq,l.header] at present
      cases Option.some.inj (Option.some.inj present)
      have ht : ty = t := Option.some.inj h.ty
      subst t
      have impossible := h.shape
      cases v <;> simp [Shape,ty,Memory.scalarElement] at impossible
    have lt := h.bound
    rw [l.memberSize inside ne h.present] at lt
    exact ⟨lt,fun eq => (ne eq).elim⟩

theorem recordTickets.issue {f : Fresh} (init : Constructed f out) (ready : Ready out f.site q) :
    heap γ f.before ⊢ |==> (heap γ out ∗ fields γ f.site q ∗ storage γ f.site) := by
  have fresh : ∀ k e, Valid f.before k e → k ∉ (recordTickets f.site q).map Prod.fst := by
    intro k e ok mem
    obtain ⟨_,hb⟩ := ok.present
    exact Nat.not_le_of_lt (Array.getElem?_eq_some_iff.mp hb).choose (recordTickets.mem.mp mem).1.1
  have pres : ∀ k e, Valid f.before k e → Valid out k e := by
    intro k e ok
    obtain ⟨_,hb⟩ := ok.present
    exact ok.transport (init.prior _ (Array.getElem?_eq_some_iff.mp hb).choose) ready.runtime
  unfold heap
  iintro W
  imod Batch.issue recordTickets.unique (fun _ _ => valid ready) fresh pres $$ W with ⟨W,H⟩
  imodintro
  iframe W
  iapply recordTickets.own.1 $$ H

theorem recordTickets.retire (l : Layout m s) (d : Destroyed s m out)
    (runtime : out.constantFloor = none) :
    heap γ m ∗ fields γ s q ∗ storage γ s ⊢ |==> heap γ out := by
  have pres : ∀ k e, Valid m k e → k ∉ (recordTickets s q).map Prod.fst → Valid out k e := by
    intro k e ok keep
    exact ok.transport (d.same _ (fun h => keep (complete l ok h))) runtime
  unfold heap
  iintro ⟨W,H⟩
  ihave T := recordTickets.own.2 $$ H
  iapply Batch.retire pres $$ [$W $T]

end Theseus.Library.Queue

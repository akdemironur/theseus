import Theseus.Library.Ring.Attachment
import Theseus.Logic.Batch

/-! Ten private tickets. The root and popper have no scalar cell.
The temporary's slot between the root and members has already retired.
The caller retains its allocation ticket throughout the borrow. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

def privateTickets (f : Fresh) (q : Buffer Int) : Batch :=
  [(cellKey f.site.data,.cell 0 (.ptr .int) .live (.ptr f.base)),
   (cellKey f.site.front,.cell 0 .ulong .live (.num q.head)),
   (cellKey f.site.used,.cell 0 .ulong .live (.num q.count)),
   (cellKey f.site.limit,.cell 0 .ulong .live (.num q.capacity)),
   (ownerKey f.bs.size,.owner .auto (.record ringName) 1),
   (ownerKey f.site.data.block,.owner .member (.ptr .int) 1),
   (ownerKey f.site.front.block,.owner .member .ulong 1),
   (ownerKey f.site.used.block,.owner .member .ulong 1),
   (ownerKey f.site.limit.block,.owner .member .ulong 1),
   (ownerKey f.site.popper.block,.owner .member (.record popperName) 1)]

namespace privateTickets
variable {f : Fresh} {q : Buffer Int} {γ : GName} {m out : Memory} {k : Key}
  {e : Entry} {n : Nat} {cells : List Int}

theorem own : tickets γ (privateTickets f q) ⊣⊢ fields f.site γ q ∗ storage f.site γ := by
  simp only [privateTickets,tickets,fields,storage,Indices.own,Counts.own,owner,cell,Fresh.site,Fresh.atSlot,Nat.add_zero]
  constructor
  · iintro ⟨A,B,C,D,E,F,G,H,I,J,-⟩; iframe
  · iintro ⟨⟨A,B,C,D⟩,E,F,G,H,I,J⟩; iframe

theorem unique : ((privateTickets f q).map Prod.fst).Nodup := by
  simp [privateTickets,ownerKey,cellKey,Fresh.atSlot,Fresh.site]

theorem mem :
    k ∈ (privateTickets f q).map Prod.fst ↔
      f.owns k.1 ∧ k.2 ≤ 1 ∧ (k.1 = f.bs.size ∨ k.1 = f.bs.size+6 → k.2 = 0) := by
  obtain ⟨j,i⟩ := k
  simp [privateTickets,ownerKey,cellKey,Fresh.atSlot,Fresh.site,Fresh.owns]
  omega

theorem valid (r : Range f.before f.base n) (entry : (k,e) ∈ privateTickets f (Buffer.borrow cells n)) :
    Valid (f.after n) k e := by
  have holds (p : Key × Entry) (eq : (k,e) = p) (ok : Valid (f.after n) p.1 p.2) :
      Valid (f.after n) k e := by rw [← eq] at ok; exact ok
  simp only [privateTickets,List.mem_cons,List.not_mem_nil,_root_.or_false] at entry
  rcases entry with a|a|a|a|a|a|a|a|a|a
  all_goals apply holds _ a
  · exact .element (Fresh.slot r .data)
  · exact .element (Fresh.slot r .front)
  · exact .element (Fresh.slot r .used)
  · exact .element (Fresh.slot r .limit)
  · exact .allocation (b := f.header .live) ⟨Fresh.nz r,f.after_root n,rfl,rfl,rfl⟩
  · exact .allocation (b := Field.data.block f n)
      ⟨Nat.succ_ne_zero _,f.after_field n .data,rfl,rfl,rfl⟩
  · exact .allocation (b := Field.front.block f n)
      ⟨Nat.succ_ne_zero _,f.after_field n .front,rfl,rfl,rfl⟩
  · exact .allocation (b := Field.used.block f n)
      ⟨Nat.succ_ne_zero _,f.after_field n .used,rfl,rfl,rfl⟩
  · exact .allocation (b := Field.limit.block f n)
      ⟨Nat.succ_ne_zero _,f.after_field n .limit,rfl,rfl,rfl⟩
  · exact .allocation (b := f.popper .live true)
      ⟨Nat.succ_ne_zero _,f.after_popper n,rfl,rfl,rfl⟩

private theorem not_record {a : Addr} {b : Block} {g : Nat} {t : Ty}
    {ph : Phase} {v : Value} {name : String}
    (h : Slot m a b g t ph v) (obj : b.ty = some (.record name)) : False := by
  cases Option.some.inj (obj.symm.trans h.ty)
  have impossible := h.shape
  cases v <;> simp [Shape,Memory.scalarElement] at impossible

theorem complete (h : Held f m) (ok : Valid m k e) (inside : f.owns k.1) :
    k ∈ (privateTickets f q).map Prod.fst := by
  rw [mem]
  refine ⟨inside,?_⟩
  cases ok with
  | allocation h => exact ⟨Nat.zero_le _,fun _ => rfl⟩
  | @element a b g t ph v slot =>
    have ne : ¬(a.block = f.bs.size ∨ a.block = f.bs.size+6) := by
      have pres := slot.present
      rintro (eq|eq)
      · obtain ⟨_,root⟩ := h.header
        rw [eq,root] at pres
        cases Option.some.inj (Option.some.inj pres)
        exact not_record slot rfl
      · obtain ⟨_,pop⟩ := h.popper
        rw [eq,pop] at pres
        cases Option.some.inj (Option.some.inj pres)
        exact not_record slot rfl
    change f.owns a.block at inside
    unfold Fresh.owns at inside
    obtain ⟨u,addr⟩ : ∃ u : Field, a.block = (u.addr f).block := by
      have : a.block = f.bs.size+2 ∨ a.block = f.bs.size+3 ∨
          a.block = f.bs.size+4 ∨ a.block = f.bs.size+5 := by omega
      rcases this with eq|eq|eq|eq
      · exact ⟨.data,eq⟩
      · exact ⟨.used,eq⟩
      · exact ⟨.limit,eq⟩
      · exact ⟨.front,eq⟩
    obtain ⟨_,member⟩ := h.member u
    have pres := slot.present
    rw [addr,member] at pres
    cases Option.some.inj (Option.some.inj pres)
    exact ⟨slot.bound,fun eq => (ne eq).elim⟩

theorem issue (r : Range f.before f.base n) :
    heap γ f.before ⊢ |==> (heap γ (f.after n) ∗ fields f.site γ (Buffer.borrow cells n) ∗
      storage f.site γ) := by
  let q := Buffer.borrow cells n
  have fresh : ∀ k e, Valid f.before k e → k ∉ (privateTickets f q).map Prod.fst := by
    intro k e ok found
    obtain ⟨_,hb⟩ := ok.present
    have old : k.1 < f.bs.size := (Array.getElem?_eq_some_iff.mp hb).choose
    have new := (mem.mp found).1
    unfold Fresh.owns at new
    omega
  have pres : ∀ k e, Valid f.before k e → Valid (f.after n) k e := by
    intro k e ok
    obtain ⟨_,hb⟩ := ok.present
    exact ok.transport ((f.constructed n).prior _ (Array.getElem?_eq_some_iff.mp hb).choose) r.runtime
  unfold heap
  iintro W
  imod Batch.issue unique (fun _ _ => valid r) fresh pres $$ W with ⟨W,H⟩
  imodintro
  iframe W
  iapply own.1 $$ H

theorem retire (h : Held f m) (d : Destroyed f m out)
    (runtime : out.constantFloor = none) :
    heap γ m ∗ fields f.site γ q ∗ storage f.site γ ⊢ |==> heap γ out := by
  have pres : ∀ k e, Valid m k e → k ∉ (privateTickets f q).map Prod.fst → Valid out k e := by
    intro k e ok keep
    exact ok.transport (d.same _ (fun inside => keep (complete h ok inside))) runtime
  unfold heap
  iintro ⟨W,H⟩
  ihave T := own.2 $$ H
  iapply Batch.retire pres $$ [$W $T]

end privateTickets
end Theseus.Library.Ring

import CombinedMethods
import CombinedClient

/-! Issue only the newly constructed owners. Old permissions remain
    valid over a store with arbitrary caller-owned blocks and scopes. -/
noncomputable section
namespace Combined.Install
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Iris Iris.BI
open OwnerDestroy (resources)
local bi (IProp CppGF)

variable {γ : GName} {m out : Memory} {f : String}

private def grants (m : Memory) :=
  resources (src m) (held m) ++ resources (dst m) none

private theorem keys (m : Memory) :
    (grants m).map Prod.fst =
      [(m.blocks.size,0),(m.blocks.size+2,0),(m.blocks.size+2,1),
       (m.blocks.size+1,0),(m.blocks.size+1,1),
       (m.blocks.size+5,0),(m.blocks.size+6,0),(m.blocks.size+6,1)] := rfl

private theorem fresh (k : Key) (e : Entry) (h : Valid m k e) :
    k ∉ (grants m).map Prod.fst := by
  obtain ⟨_,hb⟩ := h.present
  have lt := (Array.getElem?_eq_some_iff.mp hb).choose
  rw [keys]
  intro mem
  simp only [List.mem_cons,List.not_mem_nil,_root_.or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at lt <;> omega

private theorem recordValid {s : Unique.Site} {q : Unique.Point} {k : Key} {e : Entry}
    (ready : Owner.Move.Ready f out s q)
    (mem : (k,e) ∈ OwnerDestroy.record s q) : Valid out k e := by
  simp only [OwnerDestroy.record,List.mem_cons,List.not_mem_nil,_root_.or_false,
    Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := (Owner.Move.site f s).header .live)
      ⟨ready.support.nz,ready.support.header,rfl,rfl,rfl⟩
  · exact .allocation (b := s.image q) ⟨ready.slot.nz,ready.slot.present,rfl,rfl,rfl⟩
  · exact .element ready.slot

theorem issue (_rt : m.constantFloor = none)
    (prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (left : Owner.Move.Ready f out (src m) (some (m.blocks.size+1)))
    (right : Owner.Move.Ready f out (dst m) none)
    (x : Slot out ⟨m.blocks.size+1,0⟩ (Dynamic.scalar 17) 0 .int .live (.num 17)) :
    heap γ m ⊢ |==> (heap γ out ∗ (Owner.Move.view f).own γ (src m) (held m) ∗
      (Owner.Move.view f).own γ (dst m) none) := by
  have unique : ((grants m).map Prod.fst).Nodup := by rw [keys]; simp
  have checked : ∀ k e, (k,e) ∈ grants m → Valid out k e := by
    intro k e mem
    simp only [grants,resources,List.mem_append] at mem
    rcases mem with (l|payload)|(r|absent)
    · exact recordValid left l
    · simp only [held,Unique.payload,List.mem_cons,List.not_mem_nil,
        _root_.or_false,Prod.mk.injEq] at payload
      rcases payload with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .allocation (b := Dynamic.scalar 17) ⟨x.nz,x.present,rfl,rfl,rfl⟩
      · exact .element x
    · exact recordValid right r
    · cases absent
  have keep (k : Key) (e : Entry) (valid : Valid m k e) : Valid out k e := by
    obtain ⟨_,hb⟩ := valid.present
    exact valid.transport (prior _ (Array.getElem?_eq_some_iff.mp hb).choose) x.runtime
  have grant : heap γ m ⊢ |==> (heap γ out ∗ tickets γ (grants m)) :=
    Batch.issue unique checked fresh keep
  unfold grants at grant
  iintro H
  imod grant $$ H with ⟨H,X⟩
  imodintro
  iframe H
  dsimp only [Owner.Move.view]
  iapply (tickets.append _ _).1 $$ X

#print axioms issue

end Combined.Install

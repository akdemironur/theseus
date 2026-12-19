import Theseus.Library.RefArray.Local
import Theseus.Logic.Transfer

/-! The aggregate and its pointer member remain owned by the caller
through every operation. The same three tickets are required to retire
the aggregate independently of the contents of the slot array. -/
noncomputable section
namespace Theseus.Library.RefArray.Local
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {f : Local} {d : Template} {b : Block} {γ : GName}

def entries (f : Local) (d : Template) : Batch :=
  [(ownerKey (f.extent+1),.owner .auto d.ty 1),
   (ownerKey (f.extent+2),.owner .member d.dataTy 1),
   (cellKey ⟨f.extent+2,0⟩,.cell 0 d.dataTy .live (.ptr f.data.addr))]

theorem rootAt : (f.after d b).blocks[f.extent+1]? =
    some (some (((f.frame b).shape d.aggregate).header .live)) := by
  simp [after,PointerAggregate.Frame.after,frame,Array.getElem_push,extent]

theorem fieldAt : (f.after d b).blocks[f.extent+2]? =
    some (some ((f.frame b).ptrValue d.aggregate f.data.addr)) := by
  simp [after,PointerAggregate.Frame.after,frame,Array.getElem_push,extent]

theorem valid (rt : f.data.before.constantFloor = none) :
    ∀ k e, (k,e) ∈ f.entries d → Valid (f.after d b) k e := by
  intro k e mem
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation ⟨Nat.succ_ne_zero _,rootAt,rfl,rfl,rfl⟩
  · exact .allocation ⟨Nat.succ_ne_zero _,fieldAt,rfl,rfl,rfl⟩
  · exact .element ⟨Nat.succ_ne_zero _,fieldAt,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,
      runtime rt⟩

theorem covers : Covers (f.after d b) (f.entries d) (fun j => f.extent < j) := by
  intro k e h lo
  have lt := (Array.getElem?_eq_some_iff.mp h.present.choose_spec).choose
  rw [size] at lt
  have ids : k.1 = f.extent+1 ∨ k.1 = f.extent+2 := by omega
  simp only [entries,List.map_cons,List.mem_cons,List.map_nil,List.not_mem_nil,or_false]
  exact ids.imp (fun eq => h.record eq rootAt rfl) (fun eq => h.single eq fieldAt rfl)

theorem issue_entries (rt : f.data.before.constantFloor = none) :
    heap γ (f.data.install b) ⊢ |==> (heap γ (f.after d b) ∗ tickets γ (f.entries d)) := by
  have old : ∀ k e, Valid (f.data.install b) k e → k.1 ≤ f.extent := by
    intro k e h
    have lt := (Array.getElem?_eq_some_iff.mp h.present.choose_spec).choose
    simp [Automatic.Site.install] at lt
    exact Nat.le_of_lt_succ lt
  refine Batch.issue (by simp [entries,ownerKey,cellKey]) (valid rt) ?_ ?_
  · intro k e h mem
    have le := old k e h
    simp [entries,ownerKey,cellKey] at mem
    rcases mem with rfl|rfl|rfl <;> omega
  · intro k e h
    apply h.transport _ (runtime rt)
    rcases Nat.lt_or_eq_of_le (old k e h) with lt|eq
    · have prev := prior (d := d) (b := b) lt
      unfold extent at lt
      simpa [Automatic.Site.install,Array.getElem?_push,Nat.ne_of_lt lt] using prev
    · rw [eq,bufferAt]
      exact (f.data.present _).symm

end Theseus.Library.RefArray.Local

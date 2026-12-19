import Theseus.Framework.ScalarDestruction
import Theseus.Library.Queue.Record

noncomputable section
namespace Theseus.Applications.Bounded
open Logic Logic.Indexed Library Library.Queue Library.Circular Framework Iris Iris.BI
local bi (IProp CppGF)

private def leaf (s : Site) (v : Field → Value) (f : Field) : ScalarRecord.Leaf :=
  ⟨f.id,(f.addr s).block,f.offset,f.ty,v f,by cases f <;> simp [Field.ty]⟩

def physical (s : Site) (v : Field → Value) : ScalarRecord.Object :=
  ⟨s.root,s.id,cls,s.header.recordBytes,
    [.data,.capacity,.head,.count].map (leaf s v)⟩

theorem shape {m : Memory} {s : Site} (l : Library.Queue.Layout m s) :
    ∃ v, ScalarRecord.Ready m (physical s v) := by
  let v (f : Field) := (l.members f).choose
  have h (f : Field) := (l.members f).choose_spec
  refine ⟨v,l.nz,?_,l.header,?_⟩
  · simp [physical,leaf,Field.addr,Field.number,List.nodup_cons]
  intro u hu
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hu
  exact ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (f.address s).1),h f⟩

theorem footprint (s : Site) (v : Field → Value) (j : Nat) :
    (physical s v).owns j ↔ s.ownsBlock j := by
  simp [ScalarRecord.Object.owns,physical,leaf,Field.addr,Field.number,Site.ownsBlock]
  omega

theorem reclaim {s : Site} {n : Nat} {m out : Memory} (live : Live s n m)
    (d : Destroyed s m out) : Range out s.base n := by
  have runtime : out.constantFloor = none := by
    simpa [Memory.constantFloor,d.scopes] using live.range.runtime
  obtain ⟨b,hb,rest⟩ := live.range.allocated
  have away : ¬s.ownsBlock s.base.block := fun h =>
    Nat.not_le_of_lt live.layout.borrowed h.1
  exact ⟨live.range.nz,⟨b,(d.same _ away).trans hb,rest⟩,runtime⟩

end Theseus.Applications.Bounded

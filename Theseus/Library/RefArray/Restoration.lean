import Theseus.Library.RefArray.Publish
import Theseus.Library.ScalarExit

/-! Reconstruct the complete post-state from the public frame effect.
Only cells in the pointer storage may have changed. Destruction of
the aggregate precedes expiration of its borrowed array. -/
namespace Theseus.Library.RefArray.Local
open Logic Logic.Indexed

variable {f : Local} {d : Template} {b c : Block} {m : Memory} {j n : Nat}
  {p : Program} {k : Code} {vs : Stack}

theorem other (away : j ≠ f.extent) :
    (f.after d b).blocks[j]? = (f.after d c).blocks[j]? := by
  simp only [after,PointerAggregate.Frame.after,PointerAggregate.Frame.shape,
    PointerAggregate.Frame.ptrValue,frame,Array.getElem?_push,Array.size_push]
  unfold extent at away
  rw [ite_eq_right away,ite_eq_right away]

theorem same_scopes : (f.after d b).scopes = (f.after d c).scopes := by
  simp [after,frame,PointerAggregate.Frame.after,PointerAggregate.Frame.site,
    LocalAggregate.Site.scheduled,LocalAggregate.Site.named,LocalAggregate.Site.loc]

theorem normalize (step : Changes (f.after d b) m n (f.site d).writes) :
    ∃ cells, m = Method.padded (f.after d {b with cells}) n := by
  obtain ⟨cells,present⟩ := step.shape f.extent b bufferAt
  let c := {b with cells}
  let out := Method.padded (f.after d c) n
  have pad : Changes (f.after d c) out n (f.site d).writes := .holes _ _ _
  have equal : m.blocks.size = out.blocks.size := by rw [step.size,pad.size,size,size]
  have scopes : m.scopes = out.scopes := step.scopes.trans same_scopes
  have blocks : m.blocks = out.blocks := by
    apply Array.ext_getElem?
    intro i
    by_cases old : i < f.extent + 3
    · have lt : i < (f.after d b).blocks.size := by rwa [size]
      have le : i < (f.after d c).blocks.size := by rwa [size]
      rw [show out.blocks[i]? = (f.after d c).blocks[i]? from Object.holes_at le n]
      by_cases here : i = f.extent
      · rw [here,bufferAt]; exact present
      · exact (step.same i lt here).trans (other here)
    by_cases valid : i < m.blocks.size
    · exact (step.retired i (by rw [size]; omega) valid).trans
        (pad.retired i (by rw [size]; omega) (equal ▸ valid)).symm
    rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
  exact ⟨cells,congr (congrArg Memory.mk blocks) scopes⟩

def released (f : Local) (d : Template) (b : Block) (n : Nat) : Memory :=
  ⟨Object.holes (f.data.blocks.push (some b)) (n+2),(f.after d b).scopes⟩

theorem close :
    To p (.live (.destroy "" (.loc (f.site d).loc) :: k) vs (Method.padded (f.after d b) n))
      (.live k vs (f.released d b n)) := by
  have nz : (f.frame b).bs.size ≠ 0 := by rw [frame_size]; omega
  have addr : ((f.frame b).site d.aggregate).loc = (f.site d).loc := by
    simp [PointerAggregate.Frame.site,LocalAggregate.Site.loc,frame_size,site]
  rw [← addr]
  exact PointerAggregate.Frame.cleanup (f := f.frame b) (count := n)
    (a := f.data.addr) (scopes := (f.after d b).scopes) nz

theorem present : (f.released d b n).blocks[f.extent]? = some (some b) := LocalRetire.current

def returned (f : Local) (d : Template) (b : Block) (n : Nat) : Memory :=
  ⟨Object.holes f.data.blocks (n+3),(f.after d b).scopes⟩

theorem retire : Dynamic.released (f.released d b n) f.extent = f.returned d b n :=
  congrArg (fun bs => Memory.mk bs (f.after d b).scopes) LocalRetire.clear

theorem destroy (nz : f.extent ≠ 0) (simple : ScalarExit.SimpleAs b d.ptr) :
    To p (.live (.destroy "" (.loc f.data.addr) :: k) vs (f.released d b n))
      (.live k vs (f.returned d b n)) := by
  rw [← retire]
  exact ScalarExit.destroy_typed (t := d.ptr) rfl simple nz present

end Theseus.Library.RefArray.Local

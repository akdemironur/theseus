import Theseus.Framework.Shift

/-! A shifted operation can start at an arbitrary target heap.
The inverse uses the same field transposition and never renames
the caller's code, values, continuations or observable events. -/
namespace Theseus.Framework.Transport.Shift

private theorem blockTwice (d : Shift) (b : Block) :
    d.action.block (d.action.block b) = b := by
  have fields : (b.fields.map (fun f => { f with id := d.field f.id })).map
      (fun f => { f with id := d.field f.id }) = b.fields := by
    simp [List.map_map,Function.comp_def,cancel]
  by_cases selected : b.ty = some (.record d.owner)
  · simp only [Action.block,action,selected,↓reduceIte,fields]
    rw [← selected]
  · simp [Action.block,action,selected]

theorem involution (d : Shift) (m : Memory) :
    d.action.memory (d.action.memory m) = m := by
  have twice (b : Option Block) : (b.map d.action.block).map d.action.block = b := by
    cases b <;> simp [blockTwice]
  have arr : (m.blocks.map (Option.map d.action.block)).map (Option.map d.action.block) =
      m.blocks := by
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_map]
    cases m.blocks[i]? <;> simp [twice]
  simp only [Action.memory,arr]

end Theseus.Framework.Transport.Shift

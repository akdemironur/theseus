import LifetimeProposal

/-! A rejected integer is deleted at the point of rejection. The local
pointer survives the inner block and expires without a dereference. -/
namespace Transfer.Lifetime.Trial
open Theseus Logic Logic.Indexed Framework Library Library.Method Library.PointerLocal

def rejected (m : Memory) (id : String) :=
  padded (place m id (filled id .int (Fresh.fresh m))) 1

variable {m : Memory} {p : Program} {i : Info} {a : Addr} {x : Int}
  {id input cls : String} {e : Expr} {k : Code} {vs : Stack}

theorem releaseNew (read : Eval p e (Fresh.memory m id x).enter (.ptr (Fresh.fresh m))
    (Fresh.memory m id x).enter) :
    Exec p (.eval (.deleteObj i false e)) (Fresh.memory m id x).enter (rejected m id).enter := by
  have own : Disposable (Fresh.memory m id x).enter false .int 1 (some (m.blocks.size+1)) := by
    intro j eq
    obtain rfl := Option.some.inj eq
    have entry : (Fresh.memory m id x).blocks[m.blocks.size+1]? = some (some (Fresh.scalar x)) := by
      simp only [Fresh.memory,Fresh.pushed,Dynamic.install,place,Array.getElem?_push,Array.size_push,
        ↓reduceIte]
    exact ⟨Fresh.scalar x,⟨Nat.succ_ne_zero _,entry,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have eq : dropped (Fresh.memory m id x) (some (m.blocks.size+1)) = rejected m id := by
    simp [dropped,Dynamic.released,Fresh.memory,Fresh.pushed,Dynamic.install,place,rejected,
      padded,Object.holes,Array.setIfInBounds,Array.set_push]
  rw [← eq,← dropEntered]
  exact Exec.discard (own.eval (fun _ => rfl) read)

theorem expireLocal : (rejected m id).leave = padded m 2 := by
  let b := filled id .int (Fresh.fresh m)
  let bs := (m.blocks.push (some b)).push none
  let mem : Memory := ⟨bs,m.scopes⟩
  have entry : mem.blocks[m.blocks.size]? = some (some b) := by
    simp [mem,bs,Array.getElem?_push]
  have plain : Dynamic.Plain b := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have release_eq : release mem m.blocks.size = mem.expire m.blocks.size := by
    simp only [release,entry,b,filled,reserved]
  change release mem m.blocks.size = _
  rw [release_eq,plain.expire entry]
  simp [Dynamic.released,mem,bs,padded,Object.holes,Array.setIfInBounds,Array.set_push,
    show m.blocks.size < m.blocks.size+1+1 by omega]

theorem endLocal : To p (.live (.leave :: k) vs (rejected m id)) (.live k vs (padded m 2)) := by
  rw [← expireLocal (id := id)]
  apply To.leave
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,rejected,padded,place,empty]

theorem finish : (padded (Fresh.base m cls a input x) 2).leave = padded m 4 := by
  let bs := ((((m.blocks.push (some (self cls a))).push (some (param .int (.num x)))).push none).push none)
  change release (release ⟨bs,m.scopes⟩ (m.blocks.size+1)) m.blocks.size = _
  have second : bs[m.blocks.size+1]? = some (some (param .int (.num x))) := by
    simp only [bs,Array.getElem?_push,Array.size_push,↓reduceIte,Nat.ne_of_lt (Nat.lt_succ_self _),
      Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))]
  rw [release_param (m := ⟨bs,m.scopes⟩) second]
  have first : (bs.setIfInBounds (m.blocks.size+1) none)[m.blocks.size]? =
      some (some (self cls a)) := by
    simp [bs,Array.getElem?_push]; repeat' first | rfl | omega | split
  rw [release_param (t := .ptr (.record cls)) (v := .ptr a) first]
  simp [padded,Object.holes,Array.setIfInBounds,Array.set_push,bs,
    show m.blocks.size < m.blocks.size+1+1 by omega,
    show m.blocks.size < m.blocks.size+1+1+1 by omega,
    show m.blocks.size < m.blocks.size+1+1+1+1 by omega]

end Transfer.Lifetime.Trial

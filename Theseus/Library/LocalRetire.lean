import Theseus.Library.Method
import Theseus.Library.Dynamic.Storage

/-! A local placed before retired call-frame slots remains at its
original index. Retiring it extends the suffix of holes by one. -/
namespace Theseus.Library.LocalRetire
open Logic

variable {bs : Array (Option Block)} {s : List Scope} {b : Block} {n : Nat}

theorem current :
    (Object.holes (bs.push (some b)) n)[bs.size]? = some (some b) :=
  (Object.holes_at (by simp : bs.size < (bs.push (some b)).size) n).trans (by simp)

theorem clear :
    (Object.holes (bs.push (some b)) n).setIfInBounds bs.size none =
      Object.holes bs (n+1) := by
  induction n with
  | zero => simp [Object.holes,Array.setIfInBounds,Array.set_push]
  | succ n ih =>
    have lt : bs.size < (Object.holes (bs.push (some b)) n).size := by
      simp [Object.holes_size]; omega
    rw [Object.holes,Object.holes]
    simpa [Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt] using
      congrArg (fun arr => arr.push none) ih

theorem release (plain : Dynamic.Plain b) (auto : b.storage = .auto) :
    Method.release ⟨Object.holes (bs.push (some b)) n,s⟩ bs.size =
      ⟨Object.holes bs (n+1),s⟩ := by
  let m : Memory := ⟨Object.holes (bs.push (some b)) n,s⟩
  have here : m.blocks[bs.size]? = some (some b) := current
  have eq : Method.release m bs.size = m.expire bs.size := by
    rw [Method.release,here]
    cases b
    simp_all
  rw [eq,plain.expire here]
  exact congrArg (fun arr => Memory.mk arr s) clear

end Theseus.Library.LocalRetire

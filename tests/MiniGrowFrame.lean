import Theseus.Library.Mini.GrowRestore
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Library.Mini
variable {m out : Memory} {n : Nat} {s : Site} {last : Addr} {k : Code} {vs : Stack}

example {q : Theseus.Library.Mini.State} (h : Ready m s q) (i : Info)
    (ordinary : Object.Ordinary k) (room : m.blocks.size+3 ≤ 2^31) :
    To program (.live (.invoke i growName [0,1,2] :: k) (.ptr last :: .num n :: .ptr s.loc :: vs) m)
      (.live (Source.growBody.map Instr.exec ++ .leave :: .endCall growName .void :: k)
        vs (Grow.frame m s n last).enter) :=
  Grow.enter linked h rfl ordinary room

example (h : Grow.Returning m s n last out) (ex : ExceptionObject) :
    To program (.live (.propagate ex :: .endCall growName .void :: k) vs out)
        (.live (.propagate ex :: k) vs (Grow.close m out)) ∧
    (Grow.close m out).blocks[m.blocks.size+2]? = some none :=
  ⟨h.unwind,h.dead (by omega) (by omega)⟩

example (h : Grow.Returning m s n last out) :
    ¬Occupied (Grow.close m out) (m.blocks.size+1) := by
  intro live
  exact live.live (h.dead (by omega) (by omega))

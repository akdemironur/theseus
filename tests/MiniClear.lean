import Theseus.Library.Mini.ExactRemoval

open Theseus Theseus.Logic Theseus.Library Theseus.Library.Mini

variable {q : Mini.State} {x : Item} {s : Site} {m : Memory} {b : Budget}
  {p : Program} {k : Code} {phase : Phase} {vs : Stack} {i : Info}
  (link : Header.Linked library p) (plan : PlanAt m q.plan b)
  (legal : b.Legal) (ok : phase = .live ∨ phase = .destroying)
  (dispatch : Dispatch s phase k)

include link plan legal ok dispatch

-- The invoked method cannot free any member of the retained prefix,
-- including when several entries have equal values.
example (ready : Ready m s (q.push x) phase) (room : m.blocks.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.invoke i popName [0] :: k) (.ptr s.loc :: vs) m)
        (.live k (.unit :: vs) out) [x.entry] ∧
      (∀ j, (Occupied m j ∧ out.blocks[j]? = some none) ↔ x.owns j) ∧
      Ready out s q phase ∧ PlanAt out q.plan b.record := by
  obtain ⟨out,run,step,after,charged⟩ :=
    Mini.pop (i := i) (order := [0]) (stack := .ptr s.loc :: vs) (vs := vs) (k := k)
      link ready plan legal ok rfl (dispatch ready.layout.vector.direct) room
  exact ⟨out,run,fun _ => ready.pop_exact after step,after,charged⟩

-- Destruction of an empty live prefix also preserves the capacity table.
-- For nonempty prefixes the exact observed reverse word has no repetitions.
example (ready : Ready m s q phase) (room : m.blocks.size + 2*q.size + 1 ≤ 2^31) :
    ∃ out, Segment p (.live (.invoke i clearName [0] :: k) (.ptr s.loc :: vs) m)
        (.live k (.unit :: vs) out) (releases q.items) ∧
      (releases q.items).Nodup ∧
      (∀ j, (Occupied m j ∧ out.blocks[j]? = some none) ↔ inside q.items j) ∧
      Ready out s q.cleared phase ∧ PlanAt out q.plan (counted b q.items) := by
  obtain ⟨out,run,step,after,charged⟩ :=
    Mini.clear (i := i) (order := [0]) (stack := .ptr s.loc :: vs) (vs := vs)
      link ready plan legal ok rfl dispatch room
  exact ⟨out,run,releases_once ready.layout.legal.separate,fun _ => ready.clear_exact after step,
    after,charged⟩

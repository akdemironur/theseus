import Theseus.RollbackExecution
import Theseus.RunTrace

namespace Theseus.RollbackTrace

variable {p : Program} {s t u : State} {v w : List Event}

/-- Two finite fixed-policy executions from the same state agree up to
the end of the shorter one. No termination hypothesis is required. -/
theorem Walk.compare (h : Walk p .fixed s v t) (other : Walk p .fixed s w u) :
    (∃ rest, w = v ++ rest ∧ Walk p .fixed t rest u) ∨
    (∃ rest, v = w ++ rest ∧ Walk p .fixed u rest t) := by
  induction h generalizing w with
  | refl => exact .inl ⟨_, rfl, other⟩
  | cons step part ih =>
    cases other with
    | refl => exact .inr ⟨_, rfl, .cons step part⟩
    | cons start tail =>
      cases fixed_deterministic step start
      rcases ih tail with ⟨rest, rfl, continuation⟩ | ⟨rest, rfl, continuation⟩
      · exact .inl ⟨rest, (List.append_assoc ..).symm, continuation⟩
      · exact .inr ⟨rest, (List.append_assoc ..).symm, continuation⟩

/-- An arbitrary finite fixed path, possibly interrupted inside a
destructor, has either observed a prefix of the authorized calls or
already resumed the original exception after the whole episode.
The second case cannot apply when cleanup itself terminates execution. -/
theorem Episode.any_fixed_path {held : Nat → Prop} {xs : List Ticket}
    (h : Episode p .fixed held parent old tail k vs m result)
    (code : k = xs.map Ticket.instr ++ .endObject (.loc parent) :: .propagate old :: tail)
    (q : Queue held m xs)
    (attempt : Walk p .fixed (.live k vs m) w t) :
    (w <+: xs.map Event.entered) ∨
      ∃ dead rest, result = some dead ∧ w = xs.map Event.entered ++ rest ∧
        Walk p .fixed (.live (.propagate old :: tail) vs dead) rest t := by
  obtain ⟨seen, path, consumed⟩ := h.execute code q
  rcases path.walk.compare attempt with ⟨rest, word, after⟩ | ⟨rest, word, after⟩
  · cases result with
    | some dead =>
      have eq : seen = xs := consumed
      exact .inr ⟨dead, rest, rfl, eq ▸ word, after⟩
    | none =>
      cases after with
      | refl =>
        simp only [List.append_nil] at word
        exact .inl (word ▸ consumed.initial.map Event.entered)
      | cons step _ => cases step
  · exact .inl (List.IsPrefix.trans ⟨rest, word.symm⟩ (consumed.initial.map Event.entered))

/-- Each observed entry has its own reachable eligible prestate.
The no-repetition conclusion separately uses Building.execution. -/
theorem Entries.provenance {mode : Policy} {xs : List Ticket}
    (h : Entries p mode s xs u) {x : Ticket} (mem : x ∈ xs) :
    ∃ k vs m after,
      Reaches p mode s (.live (x.instr :: k) vs m) ∧ x.Eligible m ∧
      Walk p mode (.live (x.instr :: k) vs m) [.entered x] after ∧
      Reaches p mode after u := by
  induction h with
  | stop => cases mem
  | cons eligible enter body rest ih =>
    cases mem with
    | head =>
      exact ⟨_, _, _, _, .refl, eligible, enter, body.reaches.trans rest.walk.reaches⟩
    | tail _ mem =>
      obtain ⟨k, vs, m, after, path, facts⟩ := ih mem
      exact ⟨k, vs, m, after, enter.reaches.trans (body.reaches.trans path), facts⟩

theorem Ticket.no_stale_entry {x : Ticket} {m : Memory} {b : Block}
    (eligible : x.Eligible m) (now : m.blocks[x.addr.block]? = some (some b)) :
    b.generation = x.generation ∧ b.phase = .live ∧ b.destructor = some x.dtor := by
  obtain ⟨_, hb, _, phase, gen, dest, _⟩ := eligible
  rw [now] at hb
  cases hb
  exact ⟨gen, phase, dest⟩

end Theseus.RollbackTrace

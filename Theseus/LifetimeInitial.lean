import Theseus.LifetimeRoot
import Theseus.LifetimeBuild

/-! Closing the constructor contract. The main declaration creates a fresh
automatic slot. Escaping destructors are permitted only if the root itself
cannot return from construction, so any such call is during unwinding. -/

namespace Theseus.Lifetime

private theorem root_clear (n : String) (a : Addr) : Clear (rootK n a) := by
  intro ex escape
  have no : escapesCleanup ex (rootK n a) = false := rfl
  rw [escapesCleanup_iff, no] at escape
  contradiction

private theorem root_site {m : Memory} {n : String} {a g : Addr}
    (ix : a.index = 0) (present : m.blocks[a.block]? = some (some (rootBlock n)))
    (sc : m.scopes = [rootScope n a, sharedScope g]) :
    Site m n a (rootBlock n) (rootScope n a) [sharedScope g] (rootK n a) :=
  ⟨sc, .inr ⟨rfl, .head _⟩, present, ix, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, .root present rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem from_main {p : Program} {c : Class} {allow : Bool} {cost : Nat}
    (found : p.funcs.find? (·.name == "main") = some (entry c.name))
    (hlp : p.funcs.find? (·.name == helper.name) = some helper)
    (link : p.moduleLink = none) (room : 3 + cost ≤ 2^31)
    (guarded : allow = true → ¬ Returns p c.name)
    (proof : Builds p allow c.name cost (Returns p c.name)) :
    Safe p false [] (initial p) := by
  refine main_start found hlp link ?_
  intro m a g count world later ix present sc
  let request : Request p c.name cost :=
    ⟨m, g, a, rootBlock c.name, rootScope c.name a, [sharedScope g], rootK c.name a, [],
     world, by simp [OnlyMembers], root_site ix present sc, later, root_clear _ _,
     by simpa [bill, count] using room⟩
  refine proof request ?_ ?_
  · intro returns out fs bytes kids acts
    have disabled : allow = false := by
      cases allow with
      | false => rfl
      | true => exact (guarded rfl returns).elim
    subst allow
    simp only [request, List.append_nil]
    intro w scopes here _ _ _ limit desc act forest
    refine root_success w scopes later ix here rfl rfl rfl rfl rfl rfl desc act forest ?_
    simp only [bill, count, List.length_nil] at limit
    omega
  · intro out ex fs bytes w scopes here _ _ raised
    exact root_failure w scopes here rfl rfl ⟨_,rfl⟩ raised.noDtor

end Theseus.Lifetime

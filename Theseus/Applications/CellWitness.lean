import Theseus.Applications.ScopedWitness
import Theseus.Library.Concurrent.CellEntry

/-! Compare directly on the launch pool with Unit tags. No previous
witness, body proof, or universal verification result is imported. -/
namespace Theseus.Applications.Protected.Witness
open Library.Concurrent Cell

def current := Framework.Scoped.store Cell.site.id 0
def waiting :=
  ((((Pool.initial config current).start false .left).start true .both).call false ()).call true ()
def holding (t : Bool) := waiting.acquire t (config.enter t () current)

def prefixRun (t : Bool) : Option (Scheduler.Running program config) := do
  let boot : Scheduler.Reached program config (.setup config.setup) :=
    Path.refl.snoc (.boot .block)
  let [start] ← Scheduler.prepare .fixed 64 config.setup boot | none
  let grant := Scheduler.grant (p:=program) (c:=config) .fixed (fun _ _ _ z => z == 0) 64
  let [a] ← grant start false | none
  let [b] ← grant a true | none
  let [c] ← grant b t | none
  return c

theorem blocked (t : Bool) :
    Path program config (.boot (initial program)) (.running (holding t)) ∧
    (holding t).blocked (!t) ∧
    ∃ b, Step program .all (holding t).current b ∧
      Tick program config.toInterface (holding t) ((holding t).access t b) := by
  have found : (prefixRun t).map Subtype.val = some (holding t) := by cases t <;> rfl
  obtain ⟨s,_,eq⟩ := Option.map_eq_some_iff.mp found
  refine ⟨?_,?_,?_⟩
  · rw [entry.entry,←eq]
    exact s.property
  · cases t <;> exact ⟨rfl,⟨(),rfl⟩,rfl⟩
  · exact ⟨_,.call,.instruction rfl rfl .call⟩

def trial (t : Bool) : Option (Scheduler.Result program config) := do
  let [r] ← Scheduler.run program config .fixed (fun _ _ _ z => z == 0)
    64 ((Overlap.order t).map some) | none
  return r

theorem reaches (t : Bool) :
    ∃ es, Path program config (.boot (initial program))
      (.finish (Overlap.firstPair t 1 2) es (.final (.normal 2))) := by
  have found : (trial t).map (fun r => (r.log,r.exit)) =
      some (Overlap.firstPair t 1 2,2) := by cases t <;> rfl
  obtain ⟨r,_,eq⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  rw [entry.entry,←a,←b]
  exact ⟨r.events,r.path⟩

end Theseus.Applications.Protected.Witness

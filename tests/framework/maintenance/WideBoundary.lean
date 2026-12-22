import WideCall
import WideClient

/-! A same-root support test independent of a particular caller, pointer
    value, declaration identifier and choice of field slot. -/
namespace OwnerReset.Wide
open Theseus Theseus.Library

theorem Supports.incompatible {m : Memory} {s : Site} {q : Unique.Point}
    (h : Supports m s q) {t : Unique.Site} (same : t.root = s.root) (r : Unique.Point) :
    ¬OwnerDestroy.Supports m t r := by
  intro prior
  have head := prior.header
  rw [same, h.header] at head
  have lengths := congrArg (fun b : Option (Option Block) =>
    (b.bind id).map fun c => c.fields.length) head
  change some 2 = some 1 at lengths
  cases lengths

/-- Use the new observer and parent on the same input where a one-field
    operation certificate cannot be used. -/
theorem rebind {p : Program} {key : String} {pay : Nat}
    (ops : ∀ a, inputs a → Parent a p pay) (getter : Client.Observer p key)
    (a : Args) (sup : inputs a) :
    (∀ (t : Unique.Site), t.root = a.s.root → ∀ r, ¬OwnerDestroy.Supports a.m t r) ∧
    Client.RoundTrip a p key none 8 (Replay.word a.m) ∧
    ∀ j n, Unique.Target a.m (some j) → a.m.blocks[0]? = some none →
      Client.RoundTrip a p key (some (j,n)) pay [] := by
  obtain ⟨noneCase,someCase⟩ := ops a sup
  exact ⟨fun _ same r => Supports.incompatible sup same r, Client.use noneCase getter,
    fun j n target vacant => Client.use (someCase j n target vacant) getter⟩

#print axioms Supports.incompatible
#print axioms rebind
end OwnerReset.Wide

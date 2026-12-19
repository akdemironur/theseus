import Theseus.Library.Concurrent.FifoRules

/-! A source-checked client of the abstract sequential interface. Any two
admissible worker bodies may use this same implementation-independent proof. -/
namespace Theseus.Library.Concurrent.FIFO

theorem verify {p : Program} {cfg : Setup.Config} {ops : Bool → List Op} {V : Queue.View}
    (entry : Entry p cfg ops) (ok : Setup.Valid cfg)
    (eligible : ∀ t op, op ∈ ops t → valid op)
    (room : cfg.cost + 2 * remaining (source cfg ops).workers + 1 ≤ 2^31)
    (spec : Queue.CertifiedSpec p V) :
    Verified p (source cfg ops) (model cfg.n) (resources cfg V) (Result cfg.n) :=
  ⟨entry.main,eligible,fun _ => init spec ok room,method spec,
    fun _ _ _ _ _ trace _ bound => returnRule spec trace bound⟩

end Theseus.Library.Concurrent.FIFO

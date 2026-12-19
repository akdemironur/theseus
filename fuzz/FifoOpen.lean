import Program
import FifoContract

namespace Campaign
open Theseus Theseus.Library Theseus.Library.Concurrent

def job := cpp_queue_workers% program
abbrev cfg := job.input.cfg
abbrev ops := job.input.ops

theorem entry : FIFO.Entry program cfg ops := job.entry
theorem admissible : ∀ t op, op ∈ ops t → FIFO.valid op := job.admissible
theorem inhabited : ∀ t, (ops t).length > 0 := by intro t; cases t <;> decide +kernel
theorem room : cfg.cost + 2 * remaining (FIFO.source cfg ops).workers + 1 ≤ 2^31 :=
  job.room

end Campaign

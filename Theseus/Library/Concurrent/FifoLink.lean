import Theseus.Header
import Theseus.Library.Queue.Library
import Theseus.Library.Concurrent.Program
import Theseus.Library.Concurrent.FifoEntry

/-! Exact source-linked instances for the imported two-worker program. -/
namespace Theseus.Library.Concurrent.FIFO

theorem parallel_config :
    config "examples/library/parallel.cpp" 1 parallelOps = Setup.parallel := rfl

theorem entry : Entry program Setup.parallel parallelOps := by
  constructor
  · rfl
  · rfl
  · constructor <;> rfl
  · intro pop; cases pop <;> rfl
  · intro t; cases t <;> rfl
  · intro t; cases t <;> rfl
  · intro t; cases t <;> rfl
  · decide
  · decide
  · rfl
  · rfl

theorem link : Header.Linked Queue.library program := by
  constructor <;> first | rfl | decide

/-- Deliberately changing the first literal, while preserving the number
of calls and all their source locations, breaks the imported worker match. -/
theorem changed_literal (x : Int) (ne : x ≠ 10) :
    ¬ Entry program Setup.parallel (fun t => if t then parallelOps true else [.push x,.pop]) := by
  intro bad
  have eq := Option.some.inj ((bad.workers false).symm.trans (entry.workers false))
  simp [worker,workerRow,statements,parallelOps,command,workerArg,workerQueue,Op.byRef,Queue.Client.lit] at eq
  exact ne eq

theorem changed_output :
    ¬ Entry program {Setup.parallel with other := "d19"} parallelOps := by
  intro bad
  have eq := Option.some.inj ((bad.declaration).symm.trans entry.declaration)
  have bound := congrArg (fun f => match f.body with
    | .block ss => ss[3]?
    | _ => none) eq
  simp [mainFn,source,Setup.Config.decls,Logic.Indexed.Automatic.Site.localInt,Setup.parallel] at bound

end Theseus.Library.Concurrent.FIFO

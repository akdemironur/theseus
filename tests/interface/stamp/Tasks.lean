import Weak
import TaskRepresentation
import TaskStore
import TaskProvider

namespace TaskResults

theorem Provider : App.Provider :=
  Answers.Provider Answers.Representation (Answers.Store Answers.Representation)

-- Rejoin the unchanged C++ proof through the weaker consumer.
theorem Client : App.Client := by
  intro p entry link
  exact client entry (forget (Provider link))

end TaskResults

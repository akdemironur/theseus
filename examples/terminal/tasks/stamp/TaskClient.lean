import Spec
open App Theseus Logic

-- The only fact about the provider in the client proof is its API.
theorem consume {p : Program} (entry : initial p = initial program) (api : API p) :
    VerifiedMain p (· = 42) (fun _ => False) := by
  cpp_client
  exact App.nonempty

theorem Answers.Client : App.Provider → App.Client := by
  intro provider p entry link
  exact consume entry (provider link)

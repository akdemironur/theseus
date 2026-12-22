import Theseus.Framework.DiscoverExplain

/-! Inspect ordinary discovery inputs before attempting a proof. -/
namespace Theseus.Framework.Buffer.Discovery.Explain
open Lean Elab Command

/-- Select and elaborate a contract in a fresh namespace, then list its
    affine rows. The namespace remains available for checked diagnostics.
    Neither ranking nor provider elaboration runs here. -/
elab "cpp_inspect_discovery " tag:ident " from " prog:ident key:str
    " requires " pre:term:arg " modifies " frame:term:arg " ensures " post:term:arg
    " on " kind:str " from " first:num " take " count:num : command => do
  let ns := (← getCurrNamespace) ++ tag.getId
  let env ← getEnv
  unless tag.getId.isAtomic && !(env.contains ns || env.isNamespace ns) do
    throwErrorAt tag "expected a fresh, unqualified inspection name"
  let member := fun n => mkIdent (tag.getId ++ n)
  let selected := member `selected
  let commands ← pure #[
    ← `(def $selected := cpp_select% (definition $prog $key)),
    ← `(def $(member `allowed) : List Int → Int → Prop := $pre),
    ← `(def $(member `writes) : List Int → Int → Nat → Prop := $frame),
    ← `(def $(member `result) : Mutable.Post := $post),
    ← `(#cpp_discovery_rows $selected on $kind from $first take $count)]
  let saved ← get
  try
    withScope (fun sc => {sc with opts := Elab.async.set sc.opts false}) do
      for cmd in commands do
        elabCommand cmd
        if (← get).messages.hasErrors then break
    let msgs := (← get).messages
    if msgs.hasErrors then set {saved with messages := msgs}
  catch e =>
    set saved
    throw e

end Theseus.Framework.Buffer.Discovery.Explain

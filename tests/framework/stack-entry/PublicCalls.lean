import StackOpen
import LiveCalls

open Lean Meta Theseus Framework Logic.Source BitStack

/- Check both sides of the entry rule. Inspecting its use in the caller
    would miss a discarded body in the rule itself. -/
run_meta do
  let env ← getEnv
  for mod in [`OpenEntry, `OpenClient, `ParametricClient, `EntryLink, `StackHeader,
              `StackInstall, `Theseus.Framework.FiniteMode, `Theseus.Framework.FiniteLink,
              `Theseus.Framework.FiniteSequence, `Theseus.Framework.FiniteWitness] do
    if env.header.moduleNames.contains mod then throwError "unexpected import {mod}"
  let .thmInfo rule ← getConstInfo ``PublicEntry.begin | throwError "entry rule missing"
  lambdaBoundedTelescope rule.value 5 fun xs body => do
    let #[p,ss,n,entry,proof] := xs | throwError "entry parameters"
    let args ← LiveCalls.inputs body ``Main.begin 5
    for a in args, wanted in #[p,n,ss,entry,proof] do
      unless (← LiveCalls.peel 256 a).equal wanted do throwError "changed entry forwarding"
  LiveCalls.inspect ``StackCase.caller ``StackCase.body ``PublicEntry.begin StackCase.body 1

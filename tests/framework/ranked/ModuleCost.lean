import CommandCost

/-! Supplement cost_theorem with the other commands in the two measured files.
    This is a closed list for reviewed scripts, not a general Lean profiler. -/
open Lean Elab Command

namespace ModuleCost

private def setup (k : Name) : Bool :=
  [``Parser.Command.moduleDoc, ``Parser.Command.section, ``Parser.Command.namespace,
   ``Parser.Command.open, ``Parser.Command.end, ``Parser.Command.printAxioms, `Iris.biCmd].contains k

-- Use CommandCost's pinned profiler configuration and exact raw units.
private def profile (o : Options) : Options :=
  o.setBool `trace.profiler true |>.setBool `trace.profiler.useHeartbeats true
    |>.setBool `trace.Kernel true |>.set `trace.profiler.threshold (2^53 : Nat)

private def reading (x : Float) : Option Nat := do
  let n := x.toUInt64.toNat
  guard (n < 2^53 && n.toFloat == x)
  return n

private def kernel? : MessageData → Option (Nat × Nat × MessageData)
  | .withContext _ m | .withNamingContext _ m | .tagged _ m => kernel? m
  | .trace d m children => do
    guard (d.cls == `Kernel && children.isEmpty && d.result? == some .success)
    return (← reading d.startTime, ← reading d.stopTime, m)
  | _ => none

private def charge (cmd : Syntax) (start : Nat) : CommandElabM Json := do
  let tid ← IO.getTID
  let opts ← getOptions
  unless (← IO.getEnv "LEAN_NUM_THREADS") == some "1" && !Elab.async.get opts &&
      !debug.skipKernelTC.get opts && !opts.hasTrace do
    throwError "cost_cmd requires one synchronous thread, kernel checking and no outer traces"
  let some pos := cmd.getPos? | throwError "missing command start"
  let some tail := cmd.getTailPos? | throwError "missing command end"
  let before := (← getEnv).checked.get.constants.map₂
  let mut root : Option Name := none
  let mut labels : Array String := #[]
  let mut checks : Array Json := #[]
  let mut checking := 0
  let mut last := start
  if cmd.isOfKind ``Parser.Command.declaration && cmd[1].isOfKind ``Parser.Command.definition then
    let id := cmd[1][1][0]
    unless id.isIdent && id.getId.getPrefix.isAnonymous do
      throwError "expected a simple unqualified definition"
    root := some ((← getCurrNamespace) ++ id.getId)
    let old ← getTraceState
    resetTraceState
    try
      modifyScope fun s => { s with opts := profile opts }
      -- elabCommand would drain traces into messages before we can reconcile.
      withRef cmd <| elabDeclaration cmd
      for entry in ← getTraces do
        let some (a,b,m) := kernel? entry.msg | throwError "unexpected site trace"
        unless last ≤ a && a < b do throwError "overlapping kernel intervals"
        last := b
        checking := checking + (b-a)
        labels := labels.push (← m.toString)
        checks := checks.push <| Json.mkObj [("start",toJson a), ("stop",toJson b)]
    finally
      modifyScope fun s => { s with opts }
      setTraceState old
  else
    unless setup cmd.getKind do throwError "unsupported command {cmd.getKind}"
    elabCommand cmd
  if (← get).messages.hasErrors then throwError "failed inner command"
  let mut expected := #[]
  let mut found := false
  let after := (← getEnv).checked.get.constants.map₂
  for (n,c) in after.toList do
    if (before.find? n).isSome then continue
    let some main := root | throwError "unexpected setup declaration {n}"
    match c with
    | .defnInfo _ =>
      unless n == main do throwError "unexpected definition {n}"
      found := true
    | .thmInfo _ =>
      unless n.getPrefix == main && n.toString.startsWith (main.toString ++ "._proof_") do
        throwError "unexpected auxiliary theorem {n}"
    | _ => throwError "unexpected declaration {n}"
    if c.isUnsafe || c.isPartial || c.value?.any Expr.hasSorry then
      throwError "unsafe, partial or admitted definition {n}"
    expected := expected.push (← (m!"typechecking declarations {[n]}").toString)
  unless root.isSome == found && labels.toList.mergeSort == expected.toList.mergeSort &&
      labels.toList.eraseDups.length == labels.size do
    throwError "unreconciled kernel labels {labels}, expected {expected}"
  let stop ← IO.getNumHeartbeats
  unless (← IO.getTID) == tid && start < stop && last ≤ stop && stop < 2^53 do
    throwError "invalid worker or command interval"
  return Json.mkObj [("schema","theseus.module-command/1"), ("kind",toJson cmd.getKind.toString),
    ("name",toJson (root.map Name.toString)), ("atByte",toJson pos.byteIdx), ("endByte",toJson tail.byteIdx),
    ("start",toJson start), ("stop",toJson stop), ("raw",toJson (stop-start)),
    ("kernelLabels",toJson labels), ("intervals",toJson checks), ("checking",toJson checking),
    ("elaboration",toJson (stop-start-checking))]

elab "cost_cmd " c:command : command => do
  let start ← IO.getNumHeartbeats
  IO.println (← charge c start).compress

end ModuleCost

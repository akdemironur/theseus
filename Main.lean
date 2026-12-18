import Theseus.Frontend.Modules
import Theseus
import Std.Data.HashSet

open Theseus

def traceRules (p : Program) : Nat → State → IO Unit
  | 0, _ => pure ()
  | fuel + 1, s => do
    if let some (label, next) := step p s then
      IO.eprintln s!"rule {label}"
      traceRules p fuel next

private structure Options where
  fuel : Nat := 100000
  trace : Bool := false
  all : Bool := false
  nodes : Option Nat := none
  arity : Option Nat := none

private def formatOutcome : Outcome → String × UInt32
  | .terminated msg => (s!"terminate {msg}", 5)
  | .normal n => (s!"ok {n}", 0)
  | .fault (.ub msg) => (s!"ub {msg}", 3)
  | .fault (.unsupported msg) => (s!"unsupported {msg}", 2)

private def report (r : Exploration) : IO UInt32 := do
  if r.complete then IO.println "complete"
  else
    let cuts := [(r.depthCut, "fuel"), (r.nodeCut, "nodes"), (r.choiceCut, "arity")]
    IO.println ("incomplete " ++ String.intercalate " " ((cuts.filter Prod.fst).map Prod.snd))
  let mut seen : Std.HashSet String := {}
  for o in r.outcomes do
    let line := (formatOutcome o).1
    unless seen.contains line do
      IO.println line
      seen := seen.insert line
  return if r.complete then 0 else 6

private def usage :=
  "usage: theseus [--fuel N] [--trace | --all [--nodes N] [--arity 0..7]] [--module name.cppm] file.cpp"

private def execute (path : String) (opts : Options)
    (modulePath : Option String := none) : IO UInt32 := do
  if (opts.trace && opts.all) || (!opts.all && (opts.nodes.isSome || opts.arity.isSome)) then
    IO.eprintln usage
    return 1
  let program ← match modulePath with
    | none => loadProgram path
    | some interface => Frontend.Modules.load interface path
  match program with
  | .error msg =>
    IO.println s!"unsupported {msg}"
    return 2
  | .ok p =>
    if opts.all then
      return ← report (explore p (opts.nodes.getD 500000) opts.fuel (opts.arity.getD 6))
    if opts.trace then traceRules p opts.fuel (initial p)
    match run p opts.fuel (initial p) with
    | some o =>
      let (line, code) := formatOutcome o
      IO.println line
      return code
    | none => IO.println "fuel"; return 4

private def parseArgs (opts : Options) : List String → IO UInt32
  | ["--help"] => do IO.println usage; return 0
  | "--trace" :: rest => parseArgs {opts with trace := true} rest
  | "--all" :: rest => parseArgs {opts with all := true} rest
  | "--fuel" :: n :: rest => do
    let some f := n.toNat? | IO.eprintln "invalid fuel"; return 1
    parseArgs {opts with fuel := f} rest
  | "--nodes" :: n :: rest => do
    let some count := n.toNat? | IO.eprintln "invalid node budget"; return 1
    parseArgs {opts with nodes := some count} rest
  | "--arity" :: n :: rest => do
    let some a := n.toNat? | IO.eprintln "invalid arity"; return 1
    if a > 7 then IO.eprintln "arity must be at most 7"; return 1
    parseArgs {opts with arity := some a} rest
  | ["--module", interface, path] => execute path opts (some interface)
  | [path] => do
    if path.startsWith "--" then IO.eprintln usage; return 1
    execute path opts
  | _ => do IO.eprintln usage; return 1

def main := parseArgs {}

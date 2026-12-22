import Theseus.Terminal.Cli
import Theseus.Frontend.Import
import Theseus.Frontend.Modules
import Theseus.Observation
import Theseus.Coalesce
import Theseus.AllocationTrace
import Theseus
import Std.Data.HashSet

open Theseus

def traceRules (p : Program) (rules allocations : Bool) : Nat → State → IO Unit
  | 0, _ => pure ()
  | fuel + 1, s => do
    if let some (label, next) := step p s then
      if rules then IO.eprintln s!"rule {label}"
      if allocations then
        for event in AllocationTrace.observe s next do IO.eprintln event.render
      traceRules p rules allocations fuel next

private structure Options where
  fuel : Nat := 100000
  trace : Bool := false
  allocations : Bool := false
  all : Bool := false
  coalescing : Bool := false
  query : Option Int := none
  nodes : Option Nat := none
  arity : Option Nat := none
  includes : List String := []
  link : Option String := none
  instantiate : Option String := none

private def formatOutcome : Outcome → String × UInt32
  | .terminated msg => (s!"terminate {msg}", 5)
  | .normal n => (s!"ok {n}", 0)
  | .fault (.ub msg) => (s!"ub {msg}", 3)
  | .fault (.unsupported msg) => (s!"unsupported {msg}", 2)
  | .fault (.assertion msg) => (s!"abort {msg}", 7)

private def formatEvidence : Evidence → String
  | .reachable => "reachable"
  | .excluded => "excluded"
  | .inconclusive => "inconclusive"

private def coverage := "C++ coverage unassessed"

private def parseQuery (n : String) : Option Int :=
  if n.startsWith "+" then (n.drop 1).toString.toNat?.map Int.ofNat else n.toInt?

private def report (r : Exploration) (query : Option Int) (linked : Bool) : IO UInt32 := do
  if r.complete then IO.println "complete"
  else
    let cuts := [(r.depthCut, "fuel"), (r.nodeCut, "nodes"), (r.choiceCut, "arity")]
    IO.println ("incomplete " ++ String.intercalate " " ((cuts.filter Prod.fst).map Prod.snd))
  match query with
  | some n =>
    let result := assess r n
    IO.println s!"model normal {n} {formatEvidence result.normal}"
    IO.println s!"model ub {formatEvidence result.ub}"
    IO.println s!"model unsupported {formatEvidence result.unsupported}"
    if linked then IO.println s!"model assertion {formatEvidence (evidence r assertionFailure)}"
    IO.println coverage
  | none =>
    let mut seen : Std.HashSet String := {}
    for o in r.outcomes do
      let line := (formatOutcome o).1
      unless seen.contains line do
        IO.println line
        seen := seen.insert line
  return if r.complete then 0 else 6

private def usage :=
  "usage: theseus [--fuel N] [[--trace] [--allocations] | (--all | --query N) [--coalesce] [--nodes N] [--arity 0..7]] " ++
    "[--module name.cppm | [--include DIR ...] [--instantiate SOURCE] --link HEADER] file.cpp\n" ++
    "--query N implies --all and checks a normal integer result in the model.\n" ++
    Frontend.Import.usage

private def execute (path : String) (opts : Options)
    (modulePath : Option String := none) : IO UInt32 := do
  if ((opts.trace || opts.allocations) && opts.all) ||
      (!opts.all && (opts.coalescing || opts.nodes.isSome || opts.arity.isSome)) then
    IO.eprintln usage
    return 1
  if opts.link.isNone && (!opts.includes.isEmpty || opts.instantiate.isSome) then IO.eprintln usage; return 1
  let program ← match modulePath, opts.link with
    | none, none => loadProgram path
    | some interface, none => Frontend.Modules.load interface path
    | none, some header => Frontend.Import.loadLinked path header opts.includes opts.instantiate
    | some _, some _ => IO.eprintln usage; return 1
  match program with
  | .error msg =>
    IO.println s!"unsupported {msg}"
    if opts.query.isSome then IO.println coverage
    return 2
  | .ok p =>
    if opts.all then
      let search := if opts.coalescing then coalesce else explore
      return ← report (search p (opts.nodes.getD 500000) opts.fuel (opts.arity.getD 6))
        opts.query opts.link.isSome
    if opts.trace || opts.allocations then
      traceRules p opts.trace opts.allocations opts.fuel (initial p)
    match run p opts.fuel (initial p) with
    | some o =>
      let (line, code) := formatOutcome o
      IO.println line
      return code
    | none => IO.println "fuel"; return 4

private def parseArgs (opts : Options) : List String → IO UInt32
  | ["--help"] => do IO.println (Terminal.guide ++ "\n" ++ usage); return 0
  | "--trace" :: rest => parseArgs {opts with trace := true} rest
  | "--allocations" :: rest => parseArgs {opts with allocations := true} rest
  | "--coalesce" :: rest => parseArgs {opts with coalescing := true} rest
  | "--all" :: rest => parseArgs {opts with all := true} rest
  | "--query" :: n :: rest => do
    if opts.query.isSome then IO.eprintln "duplicate query"; return 1
    let some value := parseQuery n | IO.eprintln "invalid query result"; return 1
    parseArgs {opts with all := true, query := some value} rest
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
  | "--include" :: dir :: rest => parseArgs {opts with includes := opts.includes ++ [dir]} rest
  | "--instantiate" :: path :: rest => do
    if opts.instantiate.isSome then IO.eprintln usage; return 1
    parseArgs {opts with instantiate := some path} rest
  | "--link" :: header :: rest => do
    if opts.link.isSome then IO.eprintln usage; return 1
    parseArgs {opts with link := some header} rest
  | ["--module", interface, path] => execute path opts (some interface)
  | [path] => do
    if path.startsWith "--" then IO.eprintln usage; return 1
    execute path opts
  | _ => do IO.eprintln usage; return 1

def main : List String → IO UInt32
  | "import" :: args => Frontend.Import.main args
  | args@(op :: _) => if Terminal.commands.contains op || args.contains "--json" then Terminal.cli args else parseArgs {} args
  | [] => parseArgs {} []

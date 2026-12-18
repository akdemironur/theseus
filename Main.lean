import Theseus.Frontend.Modules
import Theseus

open Theseus

def traceRules (p : Program) : Nat → State → IO Unit
  | 0, _ => pure ()
  | fuel + 1, s => do
    if let some (label, next) := step p s then
      IO.eprintln s!"rule {label}"
      traceRules p fuel next

def execute (path : String) (fuel : Nat) (trace : Bool)
    (modulePath : Option String := none) : IO UInt32 := do
  let program ← match modulePath with
    | none => loadProgram path
    | some interface => Frontend.Modules.load interface path
  match program with
  | .error msg =>
    IO.println s!"unsupported {msg}"
    return 2
  | .ok p =>
    if trace then traceRules p fuel (initial p)
    match run p fuel (initial p) with
    | some (.terminated msg) => IO.println s!"terminate {msg}"; return 5
    | some (.normal n) => IO.println s!"ok {n}"; return 0
    | some (.fault (.ub msg)) => IO.println s!"ub {msg}"; return 3
    | some (.fault (.unsupported msg)) => IO.println s!"unsupported {msg}"; return 2
    | none => IO.println "fuel"; return 4

def parseArgs (fuel : Nat) (trace : Bool) : List String → IO UInt32
  | ["--help"] => do IO.println "usage: theseus [--fuel N] [--trace] [--module name.cppm] file.cpp"; return 0
  | "--trace" :: rest => parseArgs fuel true rest
  | "--fuel" :: n :: rest => do
    let some f := n.toNat? | IO.eprintln "invalid fuel"; return 1
    parseArgs f trace rest
  | ["--module", interface, path] => execute path fuel trace (some interface)
  | [path] => execute path fuel trace
  | _ => do IO.eprintln "usage: theseus [--fuel N] [--trace] [--module name.cppm] file.cpp"; return 1

def main := parseArgs 100000 false

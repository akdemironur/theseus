import Job
import Theseus.Library.Concurrent.ScheduleWorkers

/-! Opt-in companion for generated programs. Job supplies imported
source and a checked ABI. This module imports no contract or proof. -/
open Theseus Theseus.Library.Concurrent Theseus.Framework.Scoped
namespace Views

def count := (client.plan.layout abi).count

def sample (t : Bool) : Option (Scheduler.Result program client.config) := do
  let picks := [false,true,t,t,t,!t,!t,!t] ++ List.replicate (4 * (count - 2)) t
  let [r] ← Scheduler.run program client.config .fixed (fun _ _ _ z => z == 0)
    96 (picks.map some) | none
  return r

def companion (request : String) : Option (List (Scheduler.Result program client.config)) := do
  match request with
  | "all" =>
    guard (count = 2)
    Scheduler.run program client.config .all (fun _ _ _ z => z == 0)
      96 (List.replicate (4*count) none)
  | "left" => return [← sample false]
  | "right" => return [← sample true]
  | _ => none

def render (r : Scheduler.Result program client.config) : String :=
  let line := r.log.map fun event => match event with
    | .call t i old _ => s!"c {t.toNat} {i} {old}"
    | .commit t i x => s!"m {t.toNat} {i} {x}"
    | .ret t i x => s!"r {t.toNat} {i} {x}"
  String.intercalate " " (toString r.exit :: line)

end Views

def main (args : List String) : IO UInt32 := do
  let [request] := args | return 1
  let some results := Views.companion request | return 1
  if results.isEmpty then return 1
  for result in results do IO.println (Views.render result)
  return 0

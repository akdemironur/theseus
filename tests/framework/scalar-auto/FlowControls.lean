import Theseus.Framework.ScalarFlow
import Program

open Theseus Framework.Buffer.Scalar.Flow

private def lower := Demo.program.funcs[0]!
private def count := Demo.program.funcs[1]!

private def ok (f : Func) (valid : Plan → Bool) : Bool :=
  match infer f with
  | .ok plan => valid plan
  | .error _ => false

private def withLoop (f : Func) (edit : Stmt → Stmt) : Func :=
  match f.body with
  | .block ss => { f with body := .block (ss.map fun s => match s with
      | .loop t body k first => .loop t (edit body) k first
      | other => other) }
  | _ => f

private def straight (f : Func) := withLoop f fun s => match s with
  | .block ss => .seq (ss.filter fun u => match u with | .branch .. => false | _ => true)
  | other => other

private def reverseInputs (f : Func) := withLoop { f with params := f.params.reverse } fun s =>
  match s with
  | .block ss => .block (ss.map fun u => match u with
    | .branch (.binary i op x y) yes no => .branch (.binary i op y x) yes no
    | other => other)
  | other => other

#guard ok lower fun p =>
  p.slots == 6 && p.len == "d1" && p.hi == "d4" && p.locals.lookup p.hi == some (.var p.len) &&
  p.result == p.lo && p.paths.length == 2 && (Lean.toExpr p).getAppNumArgs == 10 &&
  p.paths.all (fun q => q.tests != q.resolved) && p.paths.map (·.tests.map Prod.snd) == [[true], [false]]
#guard ok (straight count) fun p =>
  p.slots == 5 && p.paths.length == 1 && p.paths[0]!.tests.isEmpty &&
  p.paths[0]!.values.lookup p.lo == some (.op "+" (.var p.lo) (.lit 1))
#guard ok (reverseInputs count) fun p =>
  p.params == [p.arg, p.len, p.ptr] && p.hi == p.len &&
  p.paths[0]!.tests == [(.op "==" (.var p.arg) (.op "[]" (.var p.ptr) (.var p.lo)), true)] &&
  p.paths[0]!.values.lookup p.result == some (.op "+" (.var p.result) (.lit 1)) &&
  p.paths[1]!.values.lookup p.result == some (.var p.result)
#guard ok (withLoop count (fun s => .seq [s,s])) fun p =>
  p.paths.map (·.tests.map Prod.snd) == [[true,true],[true,false],[false,true],[false,false]] &&
  p.paths.all (fun q => q.resolved[0]!.1 != q.resolved[1]!.1)
#guard !(ok (withLoop count (fun _ => .brk)) (fun _ => true))
#guard !(ok (withLoop count (fun s => .seq (List.replicate 9 s))) (fun _ => true))
#guard !(ok {count with params := count.params.drop 1} (fun _ => true))

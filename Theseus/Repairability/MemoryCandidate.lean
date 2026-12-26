import Theseus.Repairability.Footprint
import Theseus.Repairability.Candidate

/-! Untrusted templates for one edited function. Only the declared cells can
    appear as lvalues. Every generated body still needs Candidate.verify. -/
namespace Theseus.Repairability
namespace MemoryBody
open Candidate

private def info (ty : Ty) (cat : Cat := .prvalue) : Info := ⟨ty,cat,"replacement"⟩

private def param (x : Param) (i : Nat) : Option String := do
  match x.ty with
  | .ptr ty =>
    guard (!x.isRef)
    return s!"{← scalarName ty}* arg{i}"
  | ty => return s!"{← scalarName ty}{if x.isRef then "&" else ""} arg{i}"

private def load (x : Expr) := Expr.cast (info x.info.ty) "LValueToRValue" x

private def cell (f : Func) (r : Region) (j : Nat) : Option (Expr × String) := do
  guard (j < r.count)
  let x ← f.params[r.arg]?
  let e := Expr.var (info x.ty .lvalue) x.id
  let index := r.offset + j
  let arg := s!"arg{r.arg}"
  if x.isRef then
    guard (index == 0)
    return (e,arg)
  let .ptr ty := x.ty | none
  let idx := if convert .int index == .num index then Ty.int else Ty.long
  guard (convert idx index == .num index)
  return (.binary (info ty .lvalue) "[]" (load e) (.lit (info idx) index),
    s!"{arg}[{number idx index}]")

private def store (f : Func) (fp : Footprint) (values : List Int) :
    Option (List (Stmt × String)) := do
  match fp.regions.filter (fun r => r.write && r.count > 0), values with
  | [], [] => return []
  | [r], [v] =>
    guard (r.count == 1)
    let (lhs,text) ← cell f r 0
    let ty := lhs.info.ty
    guard (convert ty v == .num v)
    return [(.eval (.binary lhs.info "=" lhs (.lit (info ty) v)),s!"{text} = {number ty v};")]
  | _, _ => none

private def project (f : Func) (r : Region) (j : Nat) : Option (Expr × String) := do
  let (lhs,text) ← cell f r j
  let value := load lhs
  if lhs.info.ty == f.result then return (value,text)
  let kind := if f.result == .bool then "IntegralToBoolean" else "IntegralCast"
  return (.cast (info f.result) kind value,text)

/-- Readable cells are the suffix of the observation in region order.
    A preceding store may change the value through an alias. Replay checks
    the actual aliasing, the returned value and the entire post-state. -/
private def choices (f : Func) (fp : Footprint) (t : Table) (first : Act) :
    List (Expr × String) := Id.run do
  let reads := fp.regions.filter (·.read)
  let size := (reads.map (·.count)).sum
  let mut answers := []
  if t.all (fun row => row.2.1 == first.1) then
    answers := [(.lit (info f.result) first.1, number f.result first.1)]
  -- A constant needs no observation, including for a contract-only witness.
  if t.any (fun row => row.1.2.length < size) then return answers
  let mut index := 0
  for r in reads do
    for j in [:r.count] do
      let fits := t.all fun ((_,obs),(want,writes)) =>
        let fitsResult := fun x => convert f.result x == .num want
        writes.any fitsResult || obs[obs.length-size+index]?.any fitsResult
      if fits then
        if let some choice := project f r j then answers := choice :: answers
      index := index+1
  return answers.reverse

end MemoryBody
open MemoryBody in
/-- The fallback belongs to the abstract policy outside the observed calls.
    The concrete body is checked on every evaluation of the supplied inputs. -/
def memoryCandidates (p : Program) (names : List String) (fp : Footprint) (t : Table)
    (fallback : Act) : List Candidate := Id.run do
  let [name] := names | return []
  let [f] := p.funcs.filter (·.name == name) | return []
  let some result := Candidate.scalarName f.result | return []
  let some args := f.params.zipIdx.mapM (fun (x,i) => param x i) | return []
  let (_,first) :: _ := t | return []
  if convert f.result fallback.1 != .num fallback.1 then return []
  unless t.all fun ((fn,_),(v,ws)) =>
      fn == name && convert f.result v == .num v && ws == first.2 do return []
  let some stores := store f fp first.2 | return []
  let signature := s!"// {reprStr name}\n{result} replacement_0({String.intercalate ", " args})"
  return (choices f fp t first).map fun (value,text) =>
    let lines := stores ++ [(.ret (some value),s!"return {text};")]
    let source := signature ++ " {\n  " ++ String.intercalate "\n  " (lines.map Prod.snd) ++ "\n}"
    Candidate.ofBodies names [(.block (lines.map Prod.fst),source)]

end Theseus.Repairability

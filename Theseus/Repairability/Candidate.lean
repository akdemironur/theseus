import Theseus.Repairability.Inhabited
import Theseus.Repairability.Tree

/-! Construct an explicit scalar body for each edited declaration. Synthesis,
printing and coverage diagnostics do not enter the correctness statement.
The checker runs the concrete replacement under all evaluation orders. -/
namespace Theseus.Repairability

structure Candidate where
  replacement : String → Stmt
  definitionText : String
  source : String

namespace Candidate

def policy (t : Table) (fallback : Act) (k : Key) := (t.lookup k).getD fallback

private def obeys (test : Act → Bool) (t : Table) (fallback : Act) : Bool :=
  test fallback && t.all fun pair => test pair.2

variable {t : Table} {fallback : Act}

private theorem obeys_sound {test : Act → Bool} (h : obeys test t fallback = true) :
    ∀ k, test (policy t fallback k) = true := by
  intro k
  obtain ⟨d,rows⟩ := Bool.and_eq_true_iff.mp h
  unfold policy
  cases eq : t.lookup k with
  | none => exact d
  | some a =>
    obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp eq
    exact List.all_eq_true.mp rows (k,a) (by simp [e])

def finiteLegal (domain : List Act) (t : Table) (fallback : Act) :=
  obeys domain.contains t fallback

theorem finiteLegal_sound {domain : List Act} (h : finiteLegal domain t fallback = true) :
    ∀ k, policy t fallback k ∈ domain :=
  fun k => List.contains_iff_mem.mp (obeys_sound h k)

def scalarLegal (t : Table) (fallback : Act) :=
  obeys (fun a => a.2.isEmpty) t fallback

theorem scalarLegal_sound (h : scalarLegal t fallback = true) :
    ∀ k, (policy t fallback k).2 = [] :=
  fun k => List.isEmpty_iff.mp (obeys_sound h k)

def scalarName : Ty → Option String
  | .int => some "int"
  | .uint => some "unsigned int"
  | .long => some "long"
  | .ulong => some "unsigned long"
  | .uchar => some "unsigned char"
  | .bool => some "bool"
  | _ => none

def number (ty : Ty) (n : Int) : String :=
  match ty with
  | .bool => if n == 0 then "false" else "true"
  | .uint => s!"{n}u"
  | .ulong => s!"{n}ul"
  | .long => if n == -(2^63) then "(-9223372036854775807L - 1L)" else s!"{n}L"
  | .int => if n == -(2^31) then "(-2147483647 - 1)" else toString n
  | _ => toString n

private def info (ty : Ty) : Info := ⟨ty,.prvalue,"replacement"⟩

private def answer (ty : Ty) (n : Int) : Stmt × String :=
  (.ret (some (.lit (info ty) n)), s!"return {number ty n};")

private def comparison (i : Nat) (x : Param × Int) : Expr × String :=
  let (p,n) := x
  let v := Expr.cast (info p.ty) "LValueToRValue" (.var {(info p.ty) with cat := .lvalue} p.id)
  (.binary (info .bool) "==" v (.lit (info p.ty) n), s!"arg{i} == {number p.ty n}")

private def row (f : Func) (args : List Int) (n : Int) : Stmt × String := Id.run do
  let ret := answer f.result n
  let first :: rest := (f.params.zip args).mapIdx comparison | return ret
  let test := rest.foldl (fun a b =>
    (Expr.binary (info .bool) "&&" a.1 b.1, a.2 ++ " && " ++ b.2)) first
  return (.branch test.1 ret.1 .skip, s!"if ({test.2}) {ret.2}")

private def declarations (p : Program) (name : String) := p.funcs.filter (·.name == name)

private def body (p : Program) (t : Table) (fallback : Act) (name : String) (i : Nat) :
    Except String (Stmt × String) := do
  let [f] := declarations p name | throw s!"Missing or ambiguous declaration for {name}"
  let some result := scalarName f.result | throw s!"Expected an integral result for {name}"
  let mut params := []
  for param in f.params, j in [:f.params.length] do
    let some ty := scalarName param.ty | throw s!"Expected integral parameters for {name}"
    if param.isRef then throw s!"Reference parameter in {name}"
    params := s!"{ty} arg{j}" :: params
  unless convert f.result fallback.1 == .num fallback.1 do
    throw s!"Fallback out of range for {name}"
  let mut code := []
  for ((fn,args),act) in t do
    if fn != name then continue
    unless args.length == f.params.length do throw s!"Wrong arity for {name}"
    for arg in args, param in f.params do
      unless convert param.ty arg == .num arg do throw s!"Argument out of range for {name}"
    unless convert f.result act.1 == .num act.1 do throw s!"Result out of range for {name}"
    if act != fallback then code := row f args act.1 :: code
  if !f.params.isEmpty || code.isEmpty then code := answer f.result fallback.1 :: code
  let lines := code.reverse
  let signature := s!"{result} replacement_{i}({String.intercalate ", " params.reverse})"
  let text := s!"// {reprStr name}\n{signature}" ++ " {\n  " ++
    String.intercalate "\n  " (lines.map Prod.snd) ++ "\n}"
  return (.block (lines.map Prod.fst),text)

private def completeTable (names : List String) (t : Table) : Bool :=
  let keys := t.map Prod.fst
  (names.isEmpty || !t.isEmpty) && names.eraseDups == names && keys.eraseDups == keys &&
    keys.all (fun k => names.contains k.1) && names.all (fun name => keys.any (·.1 == name))

def ofBodies (names : List String) (rows : List (Stmt × String)) : Candidate :=
  let bodies := names.zip (rows.map Prod.fst)
  let definitionText := "\ndef replacement (name : String) : Stmt :=\n  ((" ++
    ((repr bodies).pretty.replace "\n" "\n    ") ++
    " : List (String × Stmt)).lookup name).getD .skip\n"
  ⟨fun name => (bodies.lookup name).getD .skip, definitionText,
    String.intercalate "\n\n" (rows.map Prod.snd)⟩

/-- A cheap way to show a class is nonempty, independently of the expected results. -/
def constant (p : Program) (names : List String) (a : Act) : Option Candidate := do
  let rows ← names.zipIdx.mapM fun (name,i) => (body p [] a name i).toOption
  return ofBodies names rows

/-- Print the AST itself in Spec. The parallel C++ rendering uses positional
parameter names because the imported program stores declaration identifiers.
Every function uses the supplied fallback outside its observed table. -/
def build (p : Program) (names : List String) (t : Table) (fallback : Act) :
    Except String Candidate := do
  unless completeTable names t do throw "Expected distinct keys covering the editable declarations"
  unless scalarLegal t fallback do throw "Only scalar responses are supported"
  let rows ← names.zipIdx.mapM fun (name,i) => body p t fallback name i
  return ofBodies names rows

/-- Record actual invocations before executing each replacement. A failed
lens, missing order, or exhausted depth invalidates coverage. -/
private def visits (p : Program) (names : List String) (view : Lens) (arity : Nat) :
    Nat → State → Option (List Key)
  | _, .final _ => some []
  | 0, .live .. => none
  | n+1, s@(.live ..) => do
    let here ← match callAt names s, view s with
      | none, none => some []
      | some c, some (key,_) => if key.1 == c.name then some [key] else none
      | _,_ => none
    let (next,full) := successors p arity s
    guard full
    let rest ← next.mapM (visits p names view arity n)
    return here ++ rest.flatten

private def covered (p : Program) (names : List String) (view : Lens) (cases : Cases)
    (t : Table) (arity fuel : Nat) : Bool := Id.run do
  unless completeTable names t && names.all (fun name => (declarations p name).length == 1) do
    return false
  let some calls := cases.mapM (fun q => visits p names view arity fuel q.1) | return false
  let seen := calls.flatten.eraseDups
  return seen.length == t.length && seen.all fun k => (t.lookup k).isSome

private def tests (cases : Cases) : List Interface.Test :=
  cases.map fun q => ⟨q.1,q.2⟩

/-- Pass the already patched program. Reject dead rows and missing calls
before checking every actual outcome and the shared response contract. -/
def verify (patched : Program) (names : List String) (view : Lens) (cases : Cases)
    (t : Table) (fallback : Act) (arity fuel : Nat) : Bool :=
  covered patched names view cases t arity fuel &&
  Interface.verify patched (tests cases) arity fuel &&
  inhabited patched cases view (policy t fallback) arity fuel

theorem verified {patched : Program} {names : List String} {view : Lens} {cases : Cases}
    {arity fuel : Nat} {allowed : Act → Prop}
    (legal : ∀ k, allowed (policy t fallback k))
    (ok : verify patched names view cases t fallback arity fuel = true) :
    Admissible patched cases view allowed ∧ Correct patched cases := by
  obtain ⟨⟨_,check⟩,hit⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  exact ⟨inhabited_sound legal hit, fun _ hq => (Interface.closes_sound
    (List.all_eq_true.mp check _ (List.mem_map_of_mem hq))).sound⟩

end Candidate
end Theseus.Repairability

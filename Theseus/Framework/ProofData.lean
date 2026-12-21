import Lean

/-! Inert candidate subterms. A version tag followed by a postorder table of
    shallow rows preserves sharing across names, levels and terms. The last
    row is the closed root. This module does not resolve declarations, check
    types, evaluate candidates or add anything to an environment. -/

namespace Theseus.Framework.ProofData
open Lean

private def maxBytes := 8388608
private def maxRows := 131072
private def maxDepth := 1536
private def maxLevels := 64
private def header := "[\"theseus.expr.1\",["

-- A chain can grow by repeatedly attaching *cached* children. Recursion
-- fuel alone would miss that. Carry the longest path at each row too.
private def height (prior : Array Nat) (row : Array Json) : Except String Nat := do
  let some (Json.str tag) := row[0]? | throw "missing tag"
  let flag := tag == "lam" || tag == "all" || tag == "let"
  let stop := if flag then row.size - 1 else row.size
  let mut h := 1
  if tag != "bvar" then
    for i in [1:stop] do
      if let some (Json.num x) := row[i]? then
        let some d := prior[← (Json.num x).getNat?]? | throw "bad reference"
        h := max h (d+1)
  if h > maxDepth then throw "graph depth"
  return h

private structure Store where
  bytes : String := header
  depths : Array Nat := #[]
  index : Std.HashMap Json Nat := {}
  exprs : ExprStructMap Nat := {}
  levels : Std.HashMap Level Nat := {}
  names : Std.HashMap Name Nat := {}
  visits : Nat := 0

private abbrev Write := StateT Store (Except String)

-- Intern again after erasing metadata, since distinct inputs can now agree.
private def putRow (fields : Array Json) : Write Nat := do
  let row := Json.arr fields
  if let some i := (← get).index[row]? then return i
  let i := (← get).depths.size
  if i ≥ maxRows then throw "row limit"
  let .ok h := height (← get).depths fields | throw "graph depth"
  let chunk := (if i == 0 then "" else ",") ++ row.compress
  if (← get).bytes.utf8ByteSize + chunk.utf8ByteSize + 2 > maxBytes then throw "byte limit"
  modify fun s => { s with
    bytes := s.bytes ++ chunk, depths := s.depths.push h,
    index := s.index.insert row i }
  return i

private def bits (n : Nat) : Write Json := do
  if n.log2 ≥ 4096 then throw "natural limit"
  return .str (toString n)

private def string (s : String) : Write Json := do
  if s.utf8ByteSize > 65536 then throw "string limit"
  return .str s

private def writeName (fuel : Nat) (n : Name) : Write Nat := do
  let fuel+1 := fuel | throw "name depth"
  if let some i := (← get).names[n]? then return i
  let i ← match n with
    | .anonymous => putRow #["anon"]
    | .str p s => do putRow #["str", ← writeName fuel p, ← string s]
    | .num p k => do putRow #["num", ← writeName fuel p, ← bits k]
  modify fun s => { s with names := s.names.insert n i }
  return i

private def writeLevel (fuel : Nat) (u : Level) : Write Nat := do
  let fuel+1 := fuel | throw "universe depth"
  if let some i := (← get).levels[u]? then return i
  let i ← match u with
    | .zero => putRow #["zero"]
    | .succ a => do putRow #["succ", ← writeLevel fuel a]
    | .max a b => do putRow #["max", ← writeLevel fuel a, ← writeLevel fuel b]
    | .imax a b => do putRow #["imax", ← writeLevel fuel a, ← writeLevel fuel b]
    | .param _ | .mvar _ => throw "open universe"
  modify fun s => { s with levels := s.levels.insert u i }
  return i

private def writeExpr (fuel : Nat) (e : Expr) : Write Nat := do
  let fuel+1 := fuel | throw "expression depth"
  if let some i := (← get).exprs[ExprStructEq.mk e]? then return i
  if (← get).visits ≥ 2 * maxRows then throw "expression visit limit"
  modify fun s => { s with visits := s.visits + 1 }
  let i ← match e with
    | .fvar _ | .mvar _ => throw "open expression"
    | .mdata _ a => writeExpr fuel a
    | .bvar n => do
      if n ≥ maxDepth then throw "binder index limit"
      putRow #["bvar", n]
    | .sort u => do putRow #["sort", ← writeLevel maxDepth u]
    | .const n us => do
      if us.length > maxLevels then throw "universe argument limit"
      let mut row : Array Json := #["const", ← writeName maxDepth n]
      for u in us do row := row.push (← writeLevel maxDepth u)
      putRow row
    | .app f a => do putRow #["app", ← writeExpr fuel f, ← writeExpr fuel a]
    | .lam n t b bi => do
      putRow #["lam", ← writeName maxDepth n, ← writeExpr fuel t, ← writeExpr fuel b, bi.toUInt64.toNat]
    | .forallE n t b bi => do
      putRow #["all", ← writeName maxDepth n, ← writeExpr fuel t, ← writeExpr fuel b, bi.toUInt64.toNat]
    | .letE n t v b nd => do
      putRow #["let", ← writeName maxDepth n, ← writeExpr fuel t, ← writeExpr fuel v,
        ← writeExpr fuel b, if nd then 1 else 0]
    | .proj n k a => do putRow #["proj", ← writeName maxDepth n, ← bits k, ← writeExpr fuel a]
    | .lit (.natVal k) => do putRow #["nat", ← bits k]
    | .lit (.strVal s) => do putRow #["text", ← string s]
  modify fun s => { s with exprs := s.exprs.insert ⟨e⟩ i }
  return i

/-- Only lambda-closed or otherwise closed inputs. Universe parameters are
    outside this version. Binder spellings, flags and nondependency survive. -/
def encode (e : Expr) : Except String String := do
  if e.hasLooseBVars then throw "loose variable"
  let (root, s) ← (writeExpr maxDepth e).run {}
  if root + 1 != s.depths.size then throw "unreachable rows"
  return s.bytes ++ "]]"

private inductive Value where
  | name (n : Name)
  | level (u : Level)
  | term (e : Expr)

private abbrev Table := Array Value

private def getRef (a : Table) (j : Json) : Except String Value := do
  let some v := a[← j.getNat?]? | throw "missing or forward reference"
  return v

private def nameAt (a : Table) (j : Json) : Except String Name := do
  let .name n ← getRef a j | throw "name expected"
  return n

private def levelAt (a : Table) (j : Json) : Except String Level := do
  let .level u ← getRef a j | throw "universe expected"
  return u

private def termAt (a : Table) (j : Json) : Except String Expr := do
  let .term e ← getRef a j | throw "term expected"
  return e

private def literalNat (j : Json) : Except String Nat := do
  let s ← j.getStr?
  if s.utf8ByteSize > 1234 then throw "natural limit"
  let some n := s.toNat? | throw "natural expected"
  if n.log2 ≥ 4096 then throw "natural limit"
  return n

private def binder (j : Json) : Except String BinderInfo := do
  match ← j.getNat? with
  | 0 => return .default
  | 1 => return .implicit
  | 2 => return .strictImplicit
  | 3 => return .instImplicit
  | _ => throw "binder annotation"

private def readRow (a : Table) (row : Array Json) : Except String Value := do
  match row.toList with
  | [.str "anon"] => return .name .anonymous
  | [.str "str", p, .str s] => return .name (.str (← nameAt a p) s)
  | [.str "num", p, k] => return .name (.num (← nameAt a p) (← literalNat k))
  | [.str "zero"] => return .level .zero
  | [.str "succ", i] => return .level (.succ (← levelAt a i))
  | [.str "max", i, j] => return .level (.max (← levelAt a i) (← levelAt a j))
  | [.str "imax", i, j] => return .level (.imax (← levelAt a i) (← levelAt a j))
  | [.str "bvar", i] =>
    let k ← i.getNat?
    if k ≥ maxDepth then throw "binder index limit"
    return .term (.bvar k)
  | [.str "sort", i] => return .term (.sort (← levelAt a i))
  | .str "const" :: n :: us => return .term (.const (← nameAt a n) (← us.mapM (levelAt a)))
  | [.str "app", f, x] => return .term (.app (← termAt a f) (← termAt a x))
  | [.str "lam", n, t, b, i] =>
    return .term (.lam (← nameAt a n) (← termAt a t) (← termAt a b) (← binder i))
  | [.str "all", n, t, b, i] =>
    return .term (.forallE (← nameAt a n) (← termAt a t) (← termAt a b) (← binder i))
  | [.str "let", n, t, v, b, nd] =>
    let flag ← nd.getNat?
    if flag > 1 then throw "let flag"
    return .term (.letE (← nameAt a n) (← termAt a t) (← termAt a v) (← termAt a b) (flag == 1))
  | [.str "proj", n, k, e] => return .term (.proj (← nameAt a n) (← literalNat k) (← termAt a e))
  | [.str "nat", k] => return .term (.lit (.natVal (← literalNat k)))
  | [.str "text", .str s] => return .term (.lit (.strVal s))
  | _ => throw "bad row"


-- Parse exactly two array layers and a table of flat rows. Numeric tokens
-- are small indices. Larger natural literals use bounded decimal strings.
open Std.Internal.Parsec Std.Internal.Parsec.String in
private def field : Parser Json := do
  if (← peek!) == '"' then
    skip
    let s ← Json.Parser.str
    if s.utf8ByteSize > 65536 then fail "string limit"
    return .str s
  let mut n := (← digit).toNat - '0'.toNat
  for _ in [:5] do
    let c ← peek!
    if !c.isDigit then break
    skip
    n := 10 * n + (c.toNat - '0'.toNat)
  return n

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def parseTable : Parser Expr := do
  skipString header
  let mut a : Table := #[]
  let mut depths := #[]
  for _ in [:maxRows] do
    skipString "["
    let mut row := #[← field]
    for _ in [:maxLevels+1] do
      if (← peek!) != ',' then break
      skip
      row := row.push (← field)
    skipString "]"
    match height depths row with
    | .error reason => fail reason
    | .ok h => depths := depths.push h
    match readRow a row with
    | .error reason => fail reason
    | .ok v => a := a.push v
    if (← peek!) != ',' then break
    skip
  skipString "]]"
  eof
  let some (.term e) := a.back? | fail "term root expected"
  return e

/-- Decode a candidate only. Re-encoding rejects unused or duplicate rows,
    alternative node orders, noncanonical tokens and out-of-budget terms.
    A consumer still owes current type, premise and dependency checks. -/
def decode (bytes : String) : Except String Expr := do
  if bytes.utf8ByteSize > maxBytes then throw "byte limit"
  let e ← Std.Internal.Parsec.String.Parser.run parseTable bytes
  if (← encode e) != bytes then throw "noncanonical proof data"
  return e

end Theseus.Framework.ProofData

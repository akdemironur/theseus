import Lean

/-! Compare local declarations from two trusted, unpartitioned object files.
    Neither file is imported. The caller pins and checks their support separately. -/
open Lean
namespace SamePayload

-- The default comparison keeps all binder names. The separate stock
-- theorem diagnostic can discard macro scopes on bound names only.
private def strip (stock : Bool) (e : Expr) : StateM (ExprStructMap Expr) Expr := do
  if let some hit := (← get).get? e then return hit
  let binder (n : Name) := if stock then n.eraseMacroScopes else n
  let result ← match e with
    | .mdata _ b => strip stock b
    | .app f a => pure (.app (← strip stock f) (← strip stock a))
    | .forallE n d b i => pure (.forallE (binder n) (← strip stock d) (← strip stock b) i)
    | .lam n d b i => pure (.lam (binder n) (← strip stock d) (← strip stock b) i)
    | .letE n d v b f => pure (.letE (binder n) (← strip stock d) (← strip stock v) (← strip stock b) f)
    | .proj n i b => pure (.proj n i (← strip stock b))
    | _ => pure e
  modify fun m => m.insert e result
  return result

private def clean (stock : Bool) (e : Expr) : Expr := ((strip stock e).run {}).1

private def same (stock : Bool) (a b : Expr) : Bool :=
  !(a.hasLooseBVars || b.hasLooseBVars || a.hasFVar || b.hasFVar || a.hasMVar || b.hasMVar) &&
    Expr.equal (clean stock a) (clean stock b)

private def compareDecl (stock : Bool) (a b : ConstantInfo) : Except String Unit := do
  unless a.name == b.name && a.levelParams == b.levelParams && a.all == b.all do
    throw "name, universe parameters or group"
  unless same stock a.type b.type do throw "statement"
  match a,b with
  | .thmInfo x, .thmInfo y =>
    unless same stock x.value y.value do throw "proof"
  | .defnInfo x, .defnInfo y =>
    unless x.safety == .safe && y.safety == .safe && x.hints == y.hints do throw "definition flags"
    unless same stock x.value y.value do throw "definition"
  | _,_ => throw "unexpected declaration kind"

private def require (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

private def read (path : System.FilePath) : IO ModuleData := do
  require ((← path.symlinkMetadata).type == .file) s!"not a regular object {path}"
  for level in [OLeanLevel.server, OLeanLevel.private] do
    require (!(← (level.adjustFileName path).pathExists)) s!"split object {path}"
  let (data, _) ← readModuleData path
  require (!data.isModule && data.constNames == data.constants.map (·.name) &&
    data.constNames.toList.eraseDups.length == data.constants.size) s!"bad local inventory {path}"
  return data

private def control (stock : Bool) (t : TheoremVal) : IO Unit := do
  -- The same proof with an identity application is well typed at the same
  -- statement. Even this beta-equivalent change must fail at the body.
  let idProof := mkApp (mkLambda `same .default t.type (mkBVar 0)) t.value
  let altered := { t with value := idProof }
  let .error "proof" := compareDecl stock (.thmInfo t) (.thmInfo altered)
    | throw (IO.userError "accepted a different proof")
  let marked := mkApp (mkLambda `same .default (.mdata {} t.type) (mkBVar 0)) (.mdata {} t.value)
  let .ok () := compareDecl stock (.thmInfo altered) (.thmInfo {t with value := marked})
    | throw (IO.userError "failed to discard nested expression metadata")

private def checkBinders : IO Unit := do
  let d := mkConst ``Nat
  let body := mkBVar 0
  let id := mkLambda `i .default d body
  require (!same true id (mkLambda `j .default d body)) "changed a binder base name"
  require (!same true id (mkLambda `i .implicit d body)) "changed binder information"
  require (!same true id (mkLambda `i .default d (mkNatLit 0))) "changed a bound occurrence"
  require (!same true d (mkConst ``Int)) "changed a constant"

/-- Count each affected type and value separately. The stock comparison
    must justify *every* metadata-only mismatch by removing binder scopes. -/
private def differences (x y : ConstantInfo) : Array String := Id.run do
  let mut changes := #[]
  if !same false x.type y.type then changes := changes.push s!"{x.name}:type"
  let matchesValue := match x,y with
    | .thmInfo a, .thmInfo b => same false a.value b.value
    | .defnInfo a, .defnInfo b => same false a.value b.value
    | _,_ => false
  if !matchesValue then changes := changes.push s!"{x.name}:value"
  return changes

def compare (left right : System.FilePath) (role : String) (stock := false) : IO Unit := do
  let (root, site, observer) ← match role with
    | "Count" => pure (`Count.Replay.exchanged, `Observers.siteA, `Observers.retainedA)
    | "Reset" => pure (`OwnerReset.Replay.exchanged, `Observers.siteB, `Observers.retainedB)
    | _ => throw (IO.userError "expected Count or Reset")
  require ((← IO.FS.realPath left) != (← IO.FS.realPath right)) "same object path"
  let a ← read left
  let b ← read right
  require (!a.imports.any (·.module == `ModuleCost) &&
    b.imports == a.imports.push { module := `ModuleCost }) "expected only a final ModuleCost import"
  require (a.constNames == b.constNames && a.extraConstNames == b.extraConstNames)
    "different local declarations"
  for n in [root, observer] do
    let some (.thmInfo t) := a.constants.find? (·.name == n)
      | throw (IO.userError s!"missing theorem {n}")
    control stock t
  let some (.defnInfo _) := a.constants.find? (·.name == site)
    | throw (IO.userError s!"missing site definition {site}")
  let mut changes := #[]
  if stock then checkBinders
  for x in a.constants, y in b.constants do
    if let .error why := compareDecl stock x y then
      throw (IO.userError s!"changed {why} at {x.name}")
    if stock then changes := changes ++ differences x y
  let extra := if stock then [("binderScopes", toJson changes)] else []
  IO.println (Json.mkObj (extra ++ [("case", toJson role), ("module", toJson ("Measured" ++ role)),
    ("imports", toJson (a.imports.map (·.module.toString))),
    ("names", toJson (a.constNames.map Name.toString)), ("meter", toJson "ModuleCost"),
    ("negative", toJson true)])).compress

end SamePayload

def main (args : List String) : IO Unit := do
  match args with
  | [left, right, role] => SamePayload.compare ⟨left⟩ ⟨right⟩ role
  | [left, right, role, "--stock"] => SamePayload.compare ⟨left⟩ ⟨right⟩ role true
  | _ => throw (IO.userError "expected BEFORE.olean METERED.olean Count|Reset [--stock]")

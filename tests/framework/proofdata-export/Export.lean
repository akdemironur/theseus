import Theseus.Framework.ReceiptFile
import Theseus.Framework.ProofData

/-! Prefix this inspection command with the single original module import.
The only candidate is the actual local value passed to Checked.exchange.
No declaration is generated for it. -/
namespace LocalExport
open Lean Theseus.Framework
open Theseus.Framework.Revalidate

private structure Profile where
  file : String
  owner : Name
  context : Name
  program : Name
  edited : Name
  assumptions : Name
  required : List Name

private def count : Profile :=
  ⟨"count", `ReceiptCount, `Count.Replay, `Pair.a, `Pair.editA, `Count.Replay.Ready,
   [`Count.Cursor.advance, `Count.Readable.compare, `Count.Replay.Miss.mk]⟩
private def reset : Profile :=
  ⟨"reset", `ReceiptReset, `OwnerReset.Replay, `Pair.b, `Pair.editB, `OwnerReset.Replay.inputs,
   [`OwnerReset.Nested.enter, `OwnerReset.Nested.body, `OwnerReset.Nested.teardown,
    `OwnerReset.Replace.liftReplacement, `OwnerReset.Replay.Retained.mk]⟩

private def Profile.parent (p : Profile) := p.context ++ `exchanged
private def Profile.domain (p : Profile) := mkConst (p.context ++ `Args)

private def goal (p : Profile) (a : Expr) : Expr :=
  mkApp5 (mkConst ``Plan.Checked) p.domain (mkConst (p.context ++ `plan))
    (mkConst (p.context ++ `law)) (mkApp2 (mkConst (p.context ++ `world)) a (mkConst p.program))
    (mkApp (mkConst (p.context ++ `prior)) a)

private structure LocalProof where
  name : Name
  type : Expr
  proof : Expr
  rest : Expr
  edge : String

private def binder? : Expr → Option LocalProof
  | .letE n t v b _ => some ⟨n,t,v,b,"let.value"⟩
  | .app (.lam n t b _) v => some ⟨n,t,v,b,"application.argument"⟩
  | _ => none

private def candidate (e : Expr) : Bool :=
  (binder? e).any (fun c => c.type.isAppOfArity ``Plan.Checked 5)

private structure Extracted where
  term : Expr
  type : Expr
  evidence : Json

/-- The admitted shape has two outer lambdas. The local value depends
only on the outer one. Check all remaining subtrees for ambiguity, even
where the DAG shares an occurrence with another branch. -/
private def extract (p : Profile) (value : Expr) : Except String Extracted := do
  let .lam a dom (.lam extra hyp node _) info := value | throw "parent shape"
  unless dom.equal p.domain && hyp.equal (mkApp (mkConst p.assumptions) (mkBVar 0)) do
    throw "binder mismatch"
  let some loc := binder? node | throw "not a proper local proof"
  unless loc.type.equal (goal p (mkBVar 1)) do throw "different checked plan"
  for e in [dom,hyp,loc.type,loc.proof,loc.rest] do
    if (e.find? candidate).isSome then throw "ambiguous local proof"
  if loc.proof.hasLooseBVar 0 || !loc.proof.hasLooseBVar 1 then throw "wrong captured binders"
  unless loc.proof.isAppOf ``Plan.Checked.mk do throw "not an assembled local plan"
  -- Trace the use of this specific local binder, under any intervening
  -- binders, by substituting a fresh marker in a copy of the continuation.
  let marker := mkFVar ⟨`selectedLocal⟩
  let consumed := (loc.rest.instantiate1 marker).find? fun e =>
    e.isAppOfArity ``Plan.Checked.exchange 12 && e.getAppArgs[8]! == marker
  unless consumed.isSome do throw "unconsumed local proof"
  let term := mkLambda a info dom (loc.proof.lowerLooseBVars 1 1)
  let type := mkForall a info dom (goal p (mkBVar 0))
  unless term.bindingBody!.liftLooseBVars 0 1 |>.equal loc.proof do throw "capture error"
  let evidence := Json.mkObj [("path",toJson ["lambda.body","lambda.body",loc.edge]),
    ("local",toJson loc.name),("outer",toJson a),("excluded",toJson extra),
    ("scope",toJson [toString dom,toString hyp]),
    ("capturedDeBruijn",toJson [1]),("consumer",toJson ``Plan.Checked.exchange),
    ("consumerArgument",toJson 8),("priorGoal",toJson (toString loc.type))]
  return ⟨term,type,evidence⟩

private def owner (env : Environment) (n : Name) : CoreM Name := do
  let some idx := env.getModuleIdxFor? n | throwError "unknown import {n}"
  return env.header.moduleNames[idx.toNat]!

private def check (env : Environment) (term expected : Expr) : CoreM Unit := do
  if term.hasLooseBVars || term.hasFVar || term.hasMVar || term.hasLevelParam || term.hasSorry then
    throwError "open or admitted proof"
  let .ok ty := Kernel.check env {} term | throwError "kernel rejected proof"
  unless Kernel.isDefEqGuarded env {} ty expected do throwError "wrong type"

/-- All three changed proof terms retain the old statement. Their
occurrence or binder evidence no longer satisfies the export policy. -/
private def controls (p : Profile) (env : Environment) (parent : TheoremVal) : CoreM Unit := do
  let .error "different checked plan" := extract { p with program := p.edited } parent.value
    | throwError "accepted edited world"
  let .lam a dom (.lam second hyp (.letE n t v body flag) i) j := parent.value
    | throwError "unexpected parent control shape"
  let wrap := fun (proof rest : Expr) =>
    mkLambda a j dom (mkLambda second i hyp (.letE n t proof rest flag))
  let duplicate := wrap v (.letE n (t.liftLooseBVars 0 1) (v.liftLooseBVars 0 1)
    (body.liftLooseBVars 0 1) flag)
  let capture := wrap (.letE `extra (hyp.liftLooseBVars 0 1) (mkBVar 0)
    (v.liftLooseBVars 0 1) true) body
  let detached := wrap v ((body.instantiate1 v).liftLooseBVars 0 1)
  for changed in [duplicate,capture,detached] do check env changed parent.type
  let .error "ambiguous local proof" := extract p duplicate | throwError "accepted duplicate"
  let .error "wrong captured binders" := extract p capture | throwError "accepted extra binder"
  let .error "unconsumed local proof" := extract p detached | throwError "accepted detached value"

/-- Generated monomorphic proof auxiliaries are confined to this one
parent. Expand their checked values. Reject all other local references. -/
private def inlineProofs (env : Environment) (p : Profile) (term : Expr) :
    CoreM (Expr × Array Name) := do
  let mut current := term
  let mut expanded := #[]
  for _ in [:16] do
    let mut defs : NameMap Expr := {}
    for n in current.getUsedConstants do
      if (← owner env n) != p.owner then continue
      let .str base suffix := n | throwError "unexpected parent constant {n}"
      unless base == p.parent && suffix.startsWith "_proof_" do
        throwError "unexpected parent dependency {n}"
      let some (.thmInfo aux) := env.checked.get.find? n | throwError "not a proof auxiliary {n}"
      unless aux.levelParams.isEmpty do throwError "polymorphic auxiliary"
      check env aux.value aux.type
      defs := defs.insert n aux.value
      expanded := expanded.push n
    if defs.isEmpty then return (current, expanded)
    current := current.replace fun e =>
      match e with
      | .const n [] => defs.find? n
      | _ => none
  throwError "proof auxiliary depth"

private def dependencies (env : Environment) (p : Profile) (term : Expr) : CoreM Unit := do
  let mut todo := term.getUsedConstants.toList
  let mut seen : NameSet := {}
  let forbidden := [p.parent,p.context ++ `parent,`Pair.editA,`Pair.editB,`Observers,
    `Count.Counter.assign,`OwnerReset.Replace.dropOld,`OwnerReset.Replace.dropSaved,
    ``Plan.Checked.revalidate,``Plan.Checked.exchange]
  while let n :: tail := todo do
    todo := tail
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden.any (·.isPrefixOf n) || (← owner env n) == p.owner then
      throwError "forbidden dependency {n}"
    let some info := env.checked.get.find? n | throwError "unknown dependency {n}"
    if let .axiomInfo _ := info then
      unless [``propext,``Classical.choice,``Quot.sound].contains n do throwError "axiom {n}"
    todo := info.type.getUsedConstants.toList ++ todo
    if let some val := info.value? (allowOpaque := true) then
      todo := val.getUsedConstants.toList ++ todo
    if let .inductInfo ind := info then todo := ind.ctors ++ todo
  for n in p.program :: p.required do
    unless seen.contains n do throwError "missing local dependency {n}"

private def exportProof (p : Profile) : CoreM Unit := do
  let env ← getEnv
  unless (← owner env p.parent) == p.owner do throwError "wrong parent module"
  unless (env.header.moduleData.filter (·.constNames.contains p.parent)).size == 1 do
    throwError "ambiguous parent"
  let some (.thmInfo parent) := env.checked.get.find? p.parent | throwError "expected theorem"
  check env parent.value parent.type
  let found ← ofExcept (extract p parent.value)
  controls p env parent
  check env found.term found.type
  let (closed,aux) ← inlineProofs env p found.term
  let text ← ofExcept (ProofData.encode closed)
  let decoded ← ofExcept (ProofData.decode text)
  check env decoded found.type
  dependencies env p decoded
  let report := Json.mkObj [("schema","theseus.local-export/1"),("parent",toJson p.parent),
    ("owner",toJson p.owner),("type",toJson (toString found.type)),("source",found.evidence),
    ("bytes",toJson text.utf8ByteSize),("inlined",toJson aux),
    ("direct",toJson (decoded.getUsedConstants.map (·.toString))),
    ("required",toJson p.required),("rejectedWorld",toJson p.edited),
    ("rejectedControls",toJson ["ambiguous","extra binder","detached"])]
  IO.FS.withFile (p.file ++ ".dag.json") .writeNew fun h => h.putStr text
  IO.println report.compress

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
run_meta do
  match ← IO.getEnv "THESEUS_ORIGINAL" with
  | some "count" => exportProof count
  | some "reset" => exportProof reset
  | _ => throwError "missing prior selection"

end LocalExport

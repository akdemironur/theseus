import Theseus.Frontend.Types

/-! Link a class template specialization selected in one translation
unit with callers whose direct and transitive uses are a subset. -/
namespace Theseus.Frontend.Selection

open Lean (Json)

private abbrev Fields := List (String × String)

def hasOverlap (decls : List (Source × Json)) : Bool :=
  decls.any fun (_, j) => kind j == "CXXRecordDecl" && (children j).any fun f =>
    kind f == "FieldDecl" && (children f).any (fun a => kind a == "NoUniqueAddressAttr")

/-- One translation unit can reuse a numeric Clang ID from another one.
    Prefix non-field identities in disjoint hex namespaces. A shared data
    member is identified by its qualified owner and its declared name. -/
private def rename (unit : String) (fields : Fields) : Nat → Json → Check Json
  | 0, _ => throw "Specialization nesting limit"
  | n+1, .arr xs => return .arr (← xs.mapM (rename unit fields n))
  | n+1, .obj obj => do
    return Json.mkObj (← obj.toList.mapM fun (key, value) => do
      if ["id", "referencedMemberDecl", "previousDecl", "typeAliasDeclId"].contains key then
        let .str id := value | throw "Unexpected Clang ID"
        let some tail := id.dropPrefix? "0x" | throw "Missing Clang ID"
        unless !tail.isEmpty && tail.toString.toList.all Char.isHexDigit do
          throw "Invalid Clang ID"
        return (key, .str ((fields.lookup id).getD ("0x" ++ unit ++ tail.toString)))
      return (key, ← rename unit fields n value))
  | _, j => pure j

def renamed (unit : String) (decls : List (Source × Json)) : Check (List (Source × Json)) := do
  let fields := decls.flatMap fun (_, j) =>
    if kind j != "CXXRecordDecl" then [] else
      (children j).filterMap fun f =>
        if kind f != "FieldDecl" then none
        else
          let overlap := (children f).any (fun a => kind a == "NoUniqueAddressAttr")
          let tag := if overlap then "overlap:" else "field:"
          some (str f "id", tag ++ str j "name" ++ "/" ++ str f "name")
  unless (fields.map Prod.fst).eraseDups.length == fields.length &&
      (fields.map Prod.snd).eraseDups.length == fields.length do
    throw "Ambiguous field identity"
  decls.mapM fun (s, j) => do pure (s, ← rename unit fields 2048 j)

/-- Restrict the separately translated library to the definitions
    materialized by the caller for the subsequent body comparison.
    Preserve caller order without conflating two specializations. -/
def restrict (lib used : Program) : Check Program := do
  let funcs ← used.funcs.mapM fun f => do
    let [selected] := lib.funcs.filter (·.name == f.name)
      | throw s!"Unselected function {f.name}"
    pure selected
  let records ← used.records.mapM fun r => do
    let [selected] := lib.records.filter (·.name == r.name)
      | throw s!"Unselected class {r.name}"
    pure selected
  let constants := funcs.filter (fun f => lib.constantFns.contains f.name)
  unless (constants.map Func.name).all used.constantFns.contains &&
      used.constantFns.all lib.constantFns.contains do
    throw "Inconsistent constant evaluation"
  return {funcs, records, constantFns := used.constantFns}

end Theseus.Frontend.Selection

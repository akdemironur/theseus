import Theseus.Frontend.Clang

/-! Concrete class template aliases. Clang often prints an unexpanded
typedef under a pointer or reference, or in the result of a method.
Use the type nodes on the instantiated declaration, never a dependent
template pattern or a guess about a user trait's meaning. -/
namespace Theseus.Frontend.Aliases
open Lean (Json)

abbrev Map := List (String × String)

private def declarations (r : Json) : List Json :=
  ((field r "concreteAliases").getArr?.toOption.getD #[]).toList

private def nodeType : Nat → Json → Option String
  | 0, _ => none
  | n+1, j => do
    match kind j, children j with
    | "BuiltinType", [] | "RecordType", [] => some (qual j)
    | "SubstTemplateTypeParmType", [x] | "TypedefType", [x] => nodeType n x
    | "QualType", [x] =>
      guard (str j "qualifiers" == "const")
      let ty ← nodeType n x
      return if ty.endsWith "*" then ty ++ "const" else "const " ++ ty
    | "TemplateSpecializationType", xs =>
      let last ← xs.getLast?
      guard (kind last == "RecordType")
      nodeType n last
    | "LValueReferenceType", [x] => return (← nodeType n x) ++ " &"
    | "RValueReferenceType", [x] => return (← nodeType n x) ++ " &&"
    | "PointerType", [x] => return (← nodeType n x) ++ " *"
    | _, _ => none

private def target? (d : Json) : Option String := do
  let [x] := children d | none
  let desugared := str (field d "type") "desugaredQualType"
  if !desugared.isEmpty then return desugared
  nodeType 64 x

/-- A self typedef can spell fewer template arguments than the complete
    key when defaults were supplied. Require the same Clang record ID. -/
def spelling? (r : Json) : Option String :=
  (declarations r).findSome? fun d => do
    let [x] := children d | none
    guard (kind x == "TemplateSpecializationType")
    let recTy ← (children x).getLast?
    guard (kind recTy == "RecordType" && kind (field recTy "decl") ==
      "ClassTemplateSpecializationDecl" && str (field recTy "decl") "id" == str r "id" &&
      !(qual recTy).isEmpty)
    return qual recTy

def global (r : Json) : Map := Id.run do
  let owner := str r "name"
  let display := (spelling? r).getD owner
  let mut out := if display == owner then [] else [(display, owner)]
  for d in declarations r do
    let some target := target? d | continue
    for scope in [owner, display].eraseDups do
      let name := scope ++ "::" ++ str d "name"
      out := (name, target) :: ("typename " ++ name, target) :: out
  return out

def forRecord (r : Json) : Map := Id.run do
  let mut out := []
  for d in declarations r do
    let some target := target? d | continue
    out := (str d "name", target) :: out
    let raw := str (field d "type") "qualType"
    if raw != target && (raw.contains "::" || raw.contains "<") then
      out := (raw, target) :: out
  return out

def resolve (s : Source) (aliases : Map) (j : Json) (name : String) : Check String := do
  let candidates : List String := aliases.filterMap (fun (a, t) => if name == a then some t else none)
  match candidates.eraseDups with
  | [] => return name
  | [t] => return t
  | _ => s.reject j s!"ambiguous concrete alias '{name}'"

end Theseus.Frontend.Aliases

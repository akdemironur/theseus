import Theseus.Frontend.Types

/-! Concrete class templates in the Clang AST. Ignore dependent patterns and
forward stubs. Only the selected concrete methods have executable bodies. -/
namespace Theseus.Frontend.Specializations

open Lean (Json)

private def argument (s : Source) (param arg : Json) : Check String := do
  if flag param "isParameterPack" then s.reject param "template parameter pack"
  match kind param with
  | "TemplateTypeParmDecl" =>
    let type := qual arg
    if type.isEmpty then s.reject arg "missing concrete template type"
    return type
  | "NonTypeTemplateParmDecl" =>
    let some value := (field arg "value").getInt?.toOption
      | s.reject arg "expected integral template argument"
    match qual param with
    | "bool" =>
      -- Clang emits true as a one-bit signed integer.
      unless [0, 1, -1].contains value do s.reject arg "invalid bool template argument"
      return if value == 0 then "false" else "true"
    | "int" | "unsigned int" | "long" | "unsigned long" => return toString value
    | _ => s.reject param "unsupported non-type template argument"
  | _ => s.reject param "unsupported template parameter"

private def selected (m : Json) : Bool :=
  flag m "isUsed" || flag m "isImplicit" || deletedMember m ||
  (children m).any (fun k => kind k == "CompoundStmt")

private def members (s : Source) (j : Json) : Check (List Json) := do
  let mut out := #[]
  for m in children j do
    match kind m with
    | "TemplateArgument" | "TypedefDecl" | "TypeAliasDecl" => continue
    | "FunctionTemplateDecl" =>
      checkAttributes s m
      for f in children m do
        if ["CXXMethodDecl", "CXXConstructorDecl"].contains (kind f) &&
            !(str f "mangledName").isEmpty && selected f then
          out := out.push f
    | "CXXMethodDecl" | "CXXConstructorDecl" | "CXXDestructorDecl" =>
      if flag m "virtual" then s.reject m "virtual function in class template"
      if selected m then out := out.push m
    | "FriendDecl" =>
      if (children m).any (fun d => ["FunctionDecl", "FunctionTemplateDecl"].contains (kind d)) then
        s.reject m "friend function in class template"
    | "CXXConversionDecl" =>
      if selected m then s.reject m "selected class conversion operator"
    | _ => out := out.push m
  return out.toList

/-- Only materialized specializations with a definition have a class
    layout. Retain declaration IDs, function types and Clang's body trees. -/
def classes (s : Source) (scope : String) (j : Json) : Check (List Json) := do
  checkAttributes s j
  let params := (children j).filter (fun p =>
    ["TemplateTypeParmDecl", "NonTypeTemplateParmDecl", "TemplateTemplateParmDecl"].contains (kind p))
  let mut out := #[]
  for c in children j do
    unless kind c == "ClassTemplateSpecializationDecl" && flag c "completeDefinition" do continue
    let args := (children c).filter (fun p => kind p == "TemplateArgument")
    unless args.length == params.length do s.reject c "incomplete specialization arguments"
    let keys ← (params.zip args).mapM (fun (param, arg) => argument s param arg)
    let name := scope ++ str j "name" ++ "<" ++ String.intercalate ", " keys ++ ">"
    let record := (c.setObjVal! "kind" (.str "CXXRecordDecl")).setObjVal! "name" (.str name)
    let aliases := (children c).filter (fun d => ["TypedefDecl", "TypeAliasDecl"].contains (kind d))
    for d in aliases do checkAttributes s d
    let record := record.setObjVal! "concreteAliases" (.arr aliases.toArray)
    out := out.push (record.setObjVal! "inner" (.arr (← members s c).toArray))
  return out.toList

end Theseus.Frontend.Specializations

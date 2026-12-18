import Theseus.Frontend.Clang
import Theseus.Syntax

namespace Theseus.Frontend
open Lean (Json)

/-- Resolve the exact declaration selected at each call, including a forward
    declaration followed by a definition and overloaded functions. -/
structure Index where
  names : List (String × String)
  definitions : List String
  records : List String
  withDefaults : List String
  constructors : List ((String × String) × String)
  methods : List (String × String)
  extending : Option String := none

def makeIndex (decls : List Json) : Index :=
  let fs := decls.filter fun j => kind j == "FunctionDecl"
  let defs := fs.filter fun j => (children j).any fun x => kind x == "CompoundStmt"
  let records := decls.filter fun j => kind j == "CXXRecordDecl" && flag j "completeDefinition"
  let constructors := records.flatMap fun r =>
    (children r).filterMap fun m =>
      if kind m != "CXXConstructorDecl" then none
      else
        let impl := if flag m "isImplicit" || str m "explicitlyDefaulted" == "default"
          then "" else str m "mangledName"
        some ((str r "name", qual m), impl)
  let methods := records.flatMap fun r =>
    (children r).filterMap fun m =>
      if kind m == "CXXMethodDecl" && !flag m "isImplicit" then
        some (str m "id", str m "mangledName")
      else none
  { names := fs.map fun j => (str j "id", str j "mangledName")
    definitions := defs.map fun j => str j "mangledName"
    records := records.map fun j => str j "name"
    withDefaults := records.filterMap fun j =>
      if (children j).any (flag · "hasInClassInitializer") then some (str j "name") else none
    constructors, methods }

/-- Clang checks const access before translation. We reject casts that can
    remove const and never collapse volatile accesses into ordinary loads. -/
private def unqualify (name : String) : String :=
  let n := name.trimAscii.toString
  let n := if n.startsWith "const " then (n.drop 6).toString else n
  if n.endsWith " const" then (n.dropEnd 6).toString else n

def removeRef (name : String) : String :=
  if name.endsWith "&&" then (name.dropEnd 2).toString
  else if name.endsWith "&" then (name.dropEnd 1).toString
  else name

def aggregateName (name : String) (count : Option Nat := none) :=
  "aggregate." ++ (count.map (fun n => s!"{n}.")).getD "" ++ name

def defaultName (name : String) (zero : Bool) :=
  (if zero then "value." else "default.") ++ name

def readTy (s : Source) (idx : Index) (j : Json) : Nat → String → Check Ty
  | 0, _ => s.reject j "type nesting limit"
  | depth + 1, name => do
    let name := unqualify name
    match name with
    | "int" => return .int
    | "unsigned int" => return .uint
    | "bool" => return .bool
    | "long" => return .long
    | "unsigned long" => return .ulong
    | "void" => return .void
    | _ =>
      if name.endsWith "*" then
        return .ptr (← readTy s idx j depth (name.dropEnd 1).toString)
      if name.endsWith "]" then
        if let [base, len] := (name.dropEnd 1).toString.splitOn "[" then
          if let some n := len.toNat? then
            let elem ← readTy s idx j depth base
            if let .record _ := elem then s.reject j "arrays of records"
            return .array elem n
      if idx.records.contains name then return .record name
      s.reject j s!"unsupported type '{name}'"

def binding (s : Source) (idx : Index) (j : Json) : Check Param := do
  let name := qual j
  let isRef := name.endsWith "&"
  let ty ← readTy s idx j 32 (removeRef name)
  return ⟨str j "id", ty, isRef⟩

def info (s : Source) (idx : Index) (j : Json) : Check Info := do
  let cat ← match str j "valueCategory" with
    | "lvalue" => pure Cat.lvalue
    | "prvalue" => pure Cat.prvalue
    | "xvalue" => pure Cat.xvalue
    | _ => s.reject j "expected an expression with a value category"
  let ty ← if kind j == "CXXNullPtrLiteralExpr" then pure (.ptr .void)
    else readTy s idx j 32 (qual j)
  return ⟨ty, cat, s.loc j⟩

def callee (s : Source) (idx : Index) : Nat → Json → Check String
  | 0, j => s.reject j "callee nesting limit"
  | n + 1, j => do
    match kind j, children j with
    | "ImplicitCastExpr", [x] =>
      unless str j "castKind" == "FunctionToPointerDecay" do
        s.reject j "expected a direct call"
      callee s idx n x
    | "ParenExpr", [x] => callee s idx n x
    | "DeclRefExpr", [] =>
      let decl := field j "referencedDecl"
      let some name := idx.names.lookup (str decl "id")
        | s.reject j "expected a direct call"
      unless idx.definitions.contains name do
        s.reject j s!"no definition of '{str decl "name"}' in this translation unit"
      return name
    | _, _ => s.reject j "unsupported callee"

end Theseus.Frontend

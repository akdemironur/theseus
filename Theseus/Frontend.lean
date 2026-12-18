import Theseus.Frontend.Records

namespace Theseus
namespace Frontend
open Lean (Json)

def translate (s : Source) (ast : Json) : Check Program := do
  let decls ← concreteDecls s ((children ast).filter fun j => !flag j "isImplicit")
  let idx ← makeIndex s decls
  let idx := {idx with standardHeaders := flag ast "standardHeaders"}
  let mut funcs := []
  let mut records := []
  for j in decls do
    if !(field (position j) "includedFrom").isNull then
      let p := position j
      let line := (field p "line").getNat?.toOption.getD 1
      let col := (field p "col").getNat?.toOption.getD 1
      throw s!"{str p "file"}:{line}:{col}: declarations in included files are unsupported"
    checkAttributes s j
    match kind j with
    | "TypeAliasDecl" | "TypedefDecl" =>
      let _ ← readTy s idx j 32 (qual j)
    | "FunctionDecl" =>
      if let some fn ← readFunction s idx j then funcs := fn :: funcs
    | "CXXRecordDecl" =>
      -- makeIndex already checked unions. They never use record layout,
      -- aggregate tails or the automatically generated special members.
      if flag j "completeDefinition" && str j "tagUsed" != "union" then
        let (record, methods) ← readRecord s idx j
        records := record :: records
        funcs := methods ++ funcs
    | _ => s.reject j "unsupported top-level declaration"
  unless funcs.any (fun f : Func => f.name == "main") do
    throw s!"{s.path}:1:1: missing definition of main"
  return {funcs := funcs.reverse, records := records.reverse, constantFns := idx.constantFns}

end Frontend

def loadProgram (path : String) : IO (Except String Program) := do
  let input ← Frontend.readUnit path
  return input.bind fun (s, ast) => Frontend.translate s ast

end Theseus

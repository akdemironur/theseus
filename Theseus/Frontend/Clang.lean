import Lean.Data.Json

/-! Clang is used for elaboration only. Nothing from the input is linked or executed. -/
namespace Theseus.Frontend
open Lean (Json)

abbrev Check := Except String

def field (j : Json) (key : String) := j.getObjValD key

def str (j : Json) (key : String) : String :=
  (field j key).getStr?.toOption.getD ""

def flag (j : Json) (key : String) : Bool :=
  (field j key).getBool?.toOption.getD false

def kind (j : Json) := str j "kind"

def children (j : Json) : List Json :=
  -- An inferred analysis result accompanies a throw-only function in Clang
  -- 22. Its body supplies all effects. Clang checks override/final constraints.
  -- The virtual slot map is computed from method signatures and base classes.
  ((field j "inner").getArr?.toOption.getD #[]).toList.filter fun x =>
    !(kind x == "InferredNoReturnAttr" && flag x "implicit") &&
    kind x != "OverrideAttr" && kind x != "FinalAttr"

def qual (j : Json) : String :=
  let t := field j "type"
  (field t "desugaredQualType").getStr?.toOption.getD (str t "qualType")

structure Source where
  path : String
  bytes : ByteArray

/-- Clang elides repeated file/line fields in its JSON. Byte offsets remain absolute
    within the file, including for UTF-8 and CRLF. Prefer a macro's expansion site. -/
def position (j : Json) : Json :=
  let loc := field j "loc"
  let p := if loc.isNull then field (field j "range") "begin" else loc
  let expansion := field p "expansionLoc"
  if expansion.isNull then p else expansion

def Source.loc (s : Source) (j : Json) : String :=
  let p := position j
  let offset := (field p "offset").getNat?.toOption.getD 0
  let (line, col) := s.bytes.foldl (fun (line, col) byte =>
      if byte == 10 then (line + 1, 1) else (line, col + 1))
      (1, 1) 0 (min s.bytes.size offset)
  s!"{s.path}:{line}:{col}"

def Source.reject {α : Type} (s : Source) (j : Json) (msg : String) : Check α :=
  .error s!"{s.loc j}: {msg} ({kind j})"

/-- Check before filtering implicit nodes. For instance, #pragma pack creates
    an implicit MaxFieldAlignmentAttr with no offset. Point to its record. -/
def checkAttributes (s : Source) (decl : Json) : Check Unit := do
  if let some attr := (children decl).find? fun x => (kind x).endsWith "Attr" then
    let j := if (field (position attr) "offset").isNull then decl else attr
    s.reject j s!"unsupported declaration attribute {kind attr}"

private def findClang : IO String := do
  if let some cmd ← IO.getEnv "CLANGXX" then return cmd
  let dirs := System.SearchPath.parse ((← IO.getEnv "PATH").getD "")
  for cmd in ["clang++", "clang++-23", "clang++-22", "clang++-21", "clang++-20",
              "clang++-19", "clang++-18", "clang++-17", "clang++-16"] do
    for dir in dirs do
      let path := dir / cmd
      if ← path.pathExists then return path.toString
  throw (IO.userError "cannot locate clang++, set CLANGXX to the compiler path")

def readUnit (path : String) : IO (Check (Source × Json)) := do
  try
    let src : Source := ⟨path, ← IO.FS.readBinFile path⟩
    let absolute ← IO.FS.realPath path
    let result ← IO.Process.output {
      cmd := ← findClang
      args := #["-x", "c++", "--target=x86_64-pc-linux-gnu", "-std=c++20",
        "-pedantic-errors", "-fsyntax-only", "-fno-color-diagnostics",
        "-Xclang", "-ast-dump=json", "--", absolute.toString]
    }
    if result.exitCode != 0 then
      return .error s!"Clang rejected input: {result.stderr.trimAscii}"
    return do
      let ast ← Json.parse result.stdout
      unless kind ast == "TranslationUnitDecl" do
        throw s!"{path}:1:1: expected a Clang translation unit"
      return (src, ast)
  catch e =>
    return .error s!"{path}: {e}"

end Theseus.Frontend

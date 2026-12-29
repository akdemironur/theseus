import Theseus.Frontend.Expressions
import Theseus.Framework.Integral

/-! Run via tests/integral_conversions.py. Read actual Clang expressions
    one by one so an intentionally unsupported compound assignment cannot
    mask any of the other cases in its translation unit. -/
open Theseus Theseus.Frontend
open Lean (Json toJson)

-- A narrowing conversion with a representable unsigned source.
open Theseus.Framework.Integral in
theorem narrowSigned : convert .int 4294967295 = .num (-1) := by
  rw [show Ty.int = Width.i32.type from rfl, Width.conversion]
  exact congrArg Value.num ((Width.exact .i32).mpr (by
    unfold Width.Representable Logic.Fits Width.modulus
    decide))

theorem rejectUnchanged : convert .int 4294967295 ≠ .num 4294967295 := by
  rw [narrowSigned, ne_eq, Value.num.injEq]
  decide

private def node (tag : String) (i : Info) (xs : List Json) : Json :=
  let name := match i.ty with
    | .bool => "bool" | .uchar => "uchar" | .int => "int"
    | .uint => "uint" | .long => "long" | .ulong => "ulong"
    | _ => "unexpected"
  let category := match i.cat with
    | .lvalue => "lvalue" | .prvalue => "prvalue" | .xvalue => "xvalue"
  toJson (Json.str tag :: Json.str name :: Json.str category :: xs)

private def shape : Expr → Json
  | .var i id => node id i []
  | .cast i k x => node k i [shape x]
  | .unary i op false x => node op i [shape x]
  | .binary i op x y => node op i [shape x, shape y]
  | .cond i c x y => node "?:" i [shape c, shape x, shape y]
  | e => .str s!"unexpected expression {repr e}"

private def check (idx : Index) (row : Json) : IO Unit := do
  let name := str row "name"
  let s : Source := ⟨name, ByteArray.empty⟩
  let ast := field row "ast"
  let expected := field row "expected"
  match expr s idx ast with
  | .ok result =>
    unless shape result == expected do
      throw (IO.userError s!"{name}: expected {expected.compress}, got {(shape result).compress}")
  | .error msg =>
    unless expected.isNull && msg.contains "compound assignment with promoted left operand" do
      throw (IO.userError msg)
  for mutant in ← IO.ofExcept (field row "mutants").getArr? do
    let label := str mutant "label"
    match expr s idx (field mutant "ast") with
    | .ok _ => throw (IO.userError s!"{name}: accepted {label}")
    | .error msg =>
      unless msg.contains "inconsistent integral conversion" do
        throw (IO.userError s!"{name}: unexpected rejection of {label}: {msg}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an integral matrix file")
  let idx ← IO.ofExcept (makeIndex ⟨path, ByteArray.empty⟩ [])
  let input ← IO.FS.Handle.mk path .read
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    check idx (← IO.ofExcept (Json.parse line))

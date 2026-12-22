import Theseus.Terminal.Core

namespace Theseus.Terminal
open Lean System

def draftMarker := "THESEUS_DRAFT"

private def readModel := "def selected := cpp_select% (definition program symbol)
def layout : Buffer.Scalar.Layout Int := Buffer.Scalar.layoutOf selected fun a n k =>
  [.ptr a, .int n, .int k]
def allowed (xs : List Int) (_ : Int) := xs.length ≤ 2147483647
def objective (_ : List Int) (_ : Int) : Nat := 0

"

private def stub := "import Spec

namespace App
theorem result : Claim program := by
  unfold Claim
  cpp_inspect

end App
"

private def scalarStub := "import Spec

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic

abbrev spec := Claim program
cpp_readonly_plan selected

theorem result : Claim program := by
  unfold Claim
  cpp_inspect

end App
"

def draft (d : Json) : String × String × List String := Id.run do
  let args := (rows d "parameters").toList.map fun p => (str p "type").replace " " ""
  let result := str d "result"
  let slots := args.length + ((rows d "occurrences").filter (str · "kind" == "VarDecl")).size
  let mut imports := "import Imported\nimport Theseus.Framework.Inspect\n"
  let mut setup := ""
  let mut choices := ["Choose the domain, result, cost, exits and frame. Replace placeholders before locking."]
  let mut claim := "p.funcs.any (·.name == symbol) = true ∧ False"
  let mut proof := stub
  let ordinary := (field d "receiver").isNull
  if ordinary && args == ["int"] && ["int","bool"].contains result then
    imports := imports ++ "import Theseus.Framework.UnaryCall\n"
    let val := if result == "bool" then "boolean false" else ".num 0"
    claim := s!"Unary.Contract p symbol (fun _ => True) (fun _ => {val}) 1"
    choices := choices ++ ["Signed input, normal return, preserve prior blocks, one retired slot."]
  else if ordinary && args == ["constint*","int","int"] && result == "int" then
    imports := imports ++ "import Theseus.Framework.ScalarInfer\n"
    setup := readModel
    claim := s!"Buffer.Scalar.Contract p symbol layout allowed (fun _ => {slots}) (fun xs k => objective xs k)"
    proof := scalarStub
    choices := choices ++ ["Confirm length vs key order or swap the bindings. Borrow the live input slice.",
      "Every original block is unchanged. Confirm the private slot count."]
  else if ordinary && args == ["int*","int"] && result == "void" then
    imports := imports ++ "import Theseus.Framework.VCMode\n"
    claim := s!"Buffer.Contract p symbol (fun xs => xs.length ≤ 2147483647) (fun _ => {slots}) (fun xs => xs)"
    choices := choices ++ ["Confirm that the second argument is the length. Own and return the same slice.",
      "Replace the identity update and check the permitted writes and slot count."]
  else
    choices := choices ++ ["No default effect for this signature. Replace False with a semantic claim."]
  let spec := imports ++ "\nopen Theseus Theseus.Framework\nnamespace App\n\n-- " ++ draftMarker ++
    "\n-- " ++ String.intercalate "\n-- " choices ++ "\n" ++ setup ++
    "def Claim (p : Program) : Prop :=\n  " ++ claim ++ "\n\nend App\n"
  return (spec,proof,choices)

end Theseus.Terminal

import Theseus.Frontend.Expressions

/-! Translation of one bounded two-thread publication idiom. Match declarations
    and capture identities in Clang's typed tree. No library body is executed. -/
namespace Theseus.Frontend.Publication
open Lean (Json)

private def target (j : Json) := str (field j "referencedDecl") "id"

private def refers (j : Json) (id : String) : Bool :=
  kind j == "DeclRefExpr" && target j == id

private def one (s : Source) (j : Json) (k : String) : Check Json := do
  let [x] := children j | s.reject j s!"expected one operand of {k}"
  unless kind j == k do s.reject j s!"expected {k} in thread publication"
  return x

private def localVar (s : Source) (j : Json) (ty : String) : Check (String × Json) := do
  let d ← one s j "DeclStmt"
  checkAttributes s d
  unless qual d == ty && (str d "storageClass").isEmpty && (str d "tls").isEmpty &&
      !(str d "id").isEmpty do s.reject d s!"expected an automatic {ty}"
  return (str d "id", ← one s d "VarDecl")

private def numeral (j : Json) (n : String) : Bool :=
  kind j == "IntegerLiteral" && qual j == "int" && str j "value" == n

private def zeroLocal (s : Source) (j : Json) : Check String := do
  let (id, x) ← localVar s j "int"
  unless numeral x "0" do s.reject x "expected int initialized to zero in thread publication"
  return id

private def payload (s : Source) (j : Json) : Check Int := do
  let negative := kind j == "UnaryOperator" && str j "opcode" == "-"
  let x ← if negative then one s j "UnaryOperator" else pure j
  unless kind x == "IntegerLiteral" && qual x == "int" do s.reject j "expected a literal int payload"
  let some n := (str x "value").toInt? | s.reject x "invalid int payload"
  return if negative then -n else n

private def worker (s : Source) (j : Json) (expected : List String) :
    Check (String × List Json) := do
  let (id, init) ← localVar s j "std::thread"
  let ctor ← one s init "ExprWithCleanups"
  let arg ← one s ctor "CXXConstructExpr"
  let lam ← one s arg "MaterializeTemporaryExpr"
  let closure :: xs := children lam | s.reject lam "missing closure"
  unless kind lam == "LambdaExpr" && kind closure == "CXXRecordDecl" do
    s.reject lam "expected a thread lambda"
  let captures := xs.dropLast
  let fields := (children closure).filter fun x => kind x == "FieldDecl"
  unless fields.length == expected.length && fields.all (fun f => (qual f).endsWith " &") &&
      captures.length == expected.length && expected.all (fun p => captures.any (refers · p)) do
    s.reject lam "expected exactly the shared variables captured by reference"
  let some body := xs.getLast? | s.reject lam "missing lambda body"
  unless kind body == "CompoundStmt" do s.reject body "expected a lambda block"
  return (id, children body)

private def methodCall (s : Source) (j : Json) (id name : String) : Check (List Json) := do
  let f :: args := children j | s.reject j s!"expected a call to {name}"
  unless kind j == "CXXMemberCallExpr" && str f "name" == name && !flag f "isArrow" do
    s.reject j s!"expected a direct call to {name}"
  let base ← one s f "MemberExpr"
  -- libstdc++ implements atomic<int> via an internal base. It may
  -- disappear in another implementation, leaving the receiver directly.
  let obj ← if kind base == "ImplicitCastExpr" && str base "castKind" == "UncheckedDerivedToBase"
    then one s base "ImplicitCastExpr" else pure base
  unless refers obj id do s.reject obj s!"unexpected receiver of {name}"
  return args

private def order (s : Source) (j : Json) (strong : String) : Check Bool := do
  let ord ← if str j "castKind" == "LValueToRValue" then one s j "ImplicitCastExpr" else pure j
  let ref := field ord "referencedDecl"
  unless kind ord == "DeclRefExpr" do s.reject j "expected a standard memory order"
  let name := str ref "name"
  let checkOrder := fun (n : String) =>
    (kind ref == "VarDecl" && name == "memory_order_" ++ n) ||
    (kind ref == "EnumConstantDecl" && name == n)
  if checkOrder strong then return true
  if checkOrder "relaxed" then return false
  s.reject j s!"expected memory_order_{strong} or memory_order_relaxed"

private def assignment (s : Source) (j : Json) (id : String) : Check Json := do
  let [lhs, rhs] := children j | s.reject j "expected a thread assignment"
  unless kind j == "BinaryOperator" && str j "opcode" == "=" && refers lhs id do
    s.reject j "unexpected assignment in thread publication"
  return rhs

private def publish (s : Source) (a b flagDecl writer reader joinW joinR : Json)
    (rest : List Json) : Check Stmt := do
  let data ← zeroLocal s a
  let result ← zeroLocal s b
  let (atom, init) ← localVar s flagDecl "std::atomic<int>"
  let zero ← one s init "CXXConstructExpr"
  unless numeral zero "0" do s.reject init "expected an atomic flag initialized to zero"
  let (w, producer) ← worker s writer [data, atom]
  let [write, store] := producer | s.reject writer "expected payload assignment followed by store"
  let value ← payload s (← assignment s write data)
  let [v, ord] ← methodCall s store atom "store" | s.reject store "expected store with explicit order"
  unless numeral v "1" do s.reject v "expected store of one"
  let release ← order s ord "release"
  let (r, consumer) ← worker s reader [data, atom, result]
  let [branch] := consumer | s.reject reader "expected one conditional read"
  let [cond, action] := children branch | s.reject branch "expected if without else"
  unless kind branch == "IfStmt" && str cond "castKind" == "IntegralToBoolean" do
    s.reject branch "expected a direct atomic load as the condition"
  let load ← one s cond "ImplicitCastExpr"
  let [ord] ← methodCall s load atom "load" | s.reject load "expected load with explicit order"
  let acquire ← order s ord "acquire"
  let action ← if kind action == "CompoundStmt" then one s action "CompoundStmt" else pure action
  let rhs ← assignment s action result
  unless str rhs "castKind" == "LValueToRValue" && refers (← one s rhs "ImplicitCastExpr") data do
    s.reject rhs "expected a conditional read of the shared data"
  for (join, id) in [(joinW, w), (joinR, r)] do
    unless (← methodCall s join id "join").isEmpty do s.reject join "expected a direct join"
  for other in rest do
    if [atom, w, r].any (fun id => usesDecl id 513 other) then
      s.reject other "thread or flag used outside the publication region"
  return .publish ⟨.void, .prvalue, s.loc writer⟩ data result value release acquire

/-- The region starts with the two ordinary locals. Keep their bindings, and
    combine only the flag, two starts and two joins into the publication rule. -/
def block (s : Source) (read : Json → Check Stmt) : List Json → Check (List Stmt)
  | [] => pure []
  | a :: rest => do
    if let b :: c :: d :: e :: f :: g :: tail := rest then
      if (children c).any (fun x => kind x == "VarDecl" && qual x == "std::atomic<int>") then
        let event ← publish s a b c d e f g tail
        return (← read a) :: (← read b) :: event :: (← block s read tail)
    return (← read a) :: (← block s read rest)

end Theseus.Frontend.Publication

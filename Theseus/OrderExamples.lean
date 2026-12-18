import Theseus.Examples

/-! Exact sets for hand-built core programs. These are theorems about
    `OutcomeOf`, independent of search order, duplicate paths and compiler
    observations. Translation of the matching C++ files is tested separately. -/
namespace Theseus.Examples

private def scalar (file pos : String) : Info :=
  ⟨.int, .prvalue, file ++ ":" ++ pos⟩

private def loadProgram (file : String) (withId : Bool)
    (observe : Info → Expr → Expr → List Stmt) : Program :=
  let i := scalar file
  let loc := fun pos => {i pos with cat := Cat.lvalue}
  let g : Func := ⟨"g", [⟨"gx", .int, true⟩], .int, .block [
    .eval (.binary (loc "1:18") "=" (.var (loc "1:18") "gx") (.lit (i "1:22") 1)),
    .ret (some (.var (loc "1:32") "gx"))], false⟩
  let h : Func := ⟨"h", [⟨"hx", .int, true⟩], .int, .block [
    .eval (.binary (loc "2:17") "=" (.var (loc "2:17") "hx") (.lit (i "2:21") 2)),
    .ret (some (.lit (i "2:31") 0))], false⟩
  let id : Func := ⟨"id", [⟨"ix", .int, false⟩], .int, .block [
    .ret (some (.cast (i "3:24") "LValueToRValue" (.var (loc "3:24") "ix")))], false⟩
  let gp := if withId then "7:15" else "6:12"
  let load := Expr.cast (i gp) "LValueToRValue"
    (.call (loc gp) "g" [.var (loc (if withId then "7:17" else "6:14")) "x"])
  let lhs := if withId then Expr.call (i "7:12") "id" [load] else load
  let rhs := Expr.call (i (if withId then "7:23" else "6:19")) "h"
    [.var (loc (if withId then "7:25" else "6:21")) "x"]
  let decl := Stmt.seq [.decl ⟨"x", .int, false⟩ (.lit (i (if withId then "6:13" else "5:13")) 0)]
  let rest := observe (i (if withId then "7:12" else "6:12")) lhs rhs
  let entry : Func := ⟨"main", [], .int, .block (decl :: rest), false⟩
  { funcs := if withId then [g, h, id, entry] else [g, h, entry] }

/-- N4861 [expr.call]/14 and [conv.lval]/3. Only the caller reads through
    the result of g. The extra call, when present, takes that value by copy. -/
def orderLoad (withId : Bool) : Program :=
  let file := if withId then "examples/order_load_id.cpp" else "examples/order_load.cpp"
  loadProgram file withId fun i lhs rhs => [.ret (some (.binary i "+" lhs rhs))]

/- Place both controls under an unsequenced root so that the scalar
   context rules must enforce the inner operator's sequencing. -/
private def plusZero (i : Info) (e : Expr) : Expr :=
  .binary i "+" e (.lit i 0)

/-- [expr.shift] requires the complete left operand, including the load,
    before h writes 2 and returns the shift count 0. -/
def orderShift : Program :=
  loadProgram "shift" false fun i lhs rhs =>
    [.ret (some (plusZero i (.binary i "<<" lhs rhs)))]

/-- [expr.log.or] skips h. In `int b = (g(x) || h(x)) + 0; return 10*x+b;`
    the final return observes both the stored value and the truth value. -/
def orderShort : Program :=
  loadProgram "short" false fun i lhs rhs =>
    let flag := {i with ty := Ty.bool}
    let test := Expr.binary flag "||" (.cast flag "IntegralToBoolean" lhs)
      (.cast flag "IntegralToBoolean" rhs)
    let read := fun name => Expr.cast i "LValueToRValue" (.var {i with cat := .lvalue} name)
    [.seq [.decl ⟨"b", .int, false⟩ (plusZero i (.cast i "IntegralCast" test))],
     .ret (some (.binary i "+" (.binary i "*" (.lit i 10) (read "x")) (read "b")))]

/-- N4861 [expr.mul]/4 and [except.throw]/2. These programs are model-only.
    A reachable division by zero rules out a native oracle ([intro.abstract]/5). -/
def orderFault (divisionLeft : Bool) : Program :=
  let i := scalar (if divisionLeft then "examples/order_fault_left.cpp"
                   else "examples/order_fault_right.cpp")
  let f : Func := ⟨"f", [], .int, .block [.ret (some (.lit (i "2:18") 1))], false⟩
  let g : Func := ⟨"g", [], .int, .block [.ret (some (.lit (i "3:18") 0))], false⟩
  let h : Func := ⟨"h", [], .int, .block [
    .eval (.raise {i "4:11" with ty := .void} (some (.lit (i "4:17") 1)))], false⟩
  let dp := i (if divisionLeft then "8:16" else "8:22")
  let div := Expr.binary dp "/" (.call dp "f" [])
    (.call (i (if divisionLeft then "8:22" else "8:28")) "g" [])
  let abrupt := Expr.call (i (if divisionLeft then "8:28" else "8:16")) "h" []
  let add := Expr.binary (i "8:16") "+"
  let sum := if divisionLeft then add div abrupt else add abrupt div
  let entry : Func := ⟨"main", [], .int, .block [
    .attempt (.block [.ret (some sum)]) [(some ⟨"caught", .int, false⟩,
      .block [.ret (some (.lit (i "10:16") 42))])]], false⟩
  { funcs := [f, g, h, entry] }

set_option maxRecDepth 32768 in
theorem orderLoad_iff (o : Outcome) :
    OutcomeOf (orderLoad false) o ↔ o = .normal 1 ∨ o = .normal 2 := by
  simpa using exactSet (orderLoad false) 2048 160 5 [.normal 1, .normal 2]
    (by decide +kernel) (by decide +kernel) o

set_option maxRecDepth 32768 in
theorem orderLoadId_iff (o : Outcome) :
    OutcomeOf (orderLoad true) o ↔ o = .normal 1 ∨ o = .normal 2 := by
  simpa using exactSet (orderLoad true) 2048 160 5 [.normal 1, .normal 2]
    (by decide +kernel) (by decide +kernel) o

set_option maxRecDepth 32768 in
theorem orderShift_iff (o : Outcome) :
    OutcomeOf orderShift o ↔ o = .normal 1 := by
  simpa using exactSet orderShift 2048 160 5 [.normal 1]
    (by decide +kernel) (by decide +kernel) o

set_option maxRecDepth 32768 in
theorem orderShort_iff (o : Outcome) :
    OutcomeOf orderShort o ↔ o = .normal 11 := by
  simpa using exactSet orderShort 2048 160 5 [.normal 11]
    (by decide +kernel) (by decide +kernel) o

set_option maxRecDepth 32768 in
theorem orderFaultLeft_iff (o : Outcome) :
    OutcomeOf (orderFault true) o ↔ o = .normal 42 ∨
      o = .fault (.ub "examples/order_fault_left.cpp:8:16: division or remainder by zero") := by
  simpa using exactSet (orderFault true) 2048 160 5 [.normal 42,
    .fault (.ub "examples/order_fault_left.cpp:8:16: division or remainder by zero")]
    (by decide +kernel) (by decide +kernel) o

set_option maxRecDepth 32768 in
theorem orderFaultRight_iff (o : Outcome) :
    OutcomeOf (orderFault false) o ↔ o = .normal 42 ∨
      o = .fault (.ub "examples/order_fault_right.cpp:8:22: division or remainder by zero") := by
  simpa using exactSet (orderFault false) 2048 160 5 [.normal 42,
    .fault (.ub "examples/order_fault_right.cpp:8:22: division or remainder by zero")]
    (by decide +kernel) (by decide +kernel) o

end Theseus.Examples

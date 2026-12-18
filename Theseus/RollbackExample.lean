import Theseus.Examples

namespace Theseus.RollbackExample

private def value (ty : Ty) : Info := ⟨ty, .prvalue, "nested rollback"⟩
private def loc (ty : Ty) : Info := {value ty with cat := .lvalue}
private def int (n : Int) := Expr.lit (value .int) n
private def receiver (name : String) : Param := ⟨"this", .ptr (.record name), false⟩

private def self (name : String) : Expr :=
  let t := Ty.record name
  let ptr := Expr.cast (value (.ptr t)) "LValueToRValue" (.var (loc (.ptr t)) "this")
  .unary (loc t) "*" false ptr

private def leafCtor (name : String) (field : Param) : Func :=
  let arg : Param := ⟨name ++ ".value", .int, true⟩
  ⟨name, [receiver name, arg], .void, .seq [
    .fieldInit field (.var (loc .int) arg.id), .block []], false⟩

private def update (obj : Expr) (field : Param) (op : String) (n : Int) : Stmt :=
  .eval (.binary (loc .int) op (.member (loc .int) obj field.id) (int n))

private def raiseInt (n : Int) : Stmt :=
  .eval (.raise (value .void) (some (int n)))

/-- Each leaf binds its own reference to the same local. Failure in a
    constructor argument interrupts construction before the selected
    leaf starts. Otherwise the owner throws after both initializations. -/
private def ownerProgram (escape : Bool) (failAt : Option Bool) : Program :=
  let firstRef : Param := ⟨"First.n", .int, true⟩
  let lastRef : Param := ⟨"Last.n", .int, true⟩
  let first : Param := ⟨"first", .record "First", false⟩
  let last : Param := ⟨"last", .record "Last", false⟩
  let firstDtor : Func := ⟨"~First", [receiver "First"], .void,
    .seq [.block [update (self "First") firstRef "+=" 2]], true⟩
  let lastBody := update (self "Last") lastRef "=" 40 :: (if escape then [raiseInt 2] else [])
  let lastDtor : Func := ⟨"~Last", [receiver "Last"], .void, .seq [.block lastBody], false⟩
  let arg := Expr.var (loc .int) "Owner.value"
  let argument (second : Bool) :=
    if failAt == some second then
      Expr.binary (loc .int) "," (.raise (value .void) (some (int 1))) arg
    else arg
  let ownerCtor : Func := ⟨"Owner", [receiver "Owner", ⟨"Owner.value", .int, true⟩], .void,
    .seq [.fieldInit first (.construct (value first.ty) "First" [argument false]),
          .fieldInit last (.construct (value last.ty) "Last" [argument true]),
          .block [raiseInt 1]], false⟩
  let member := Expr.member (loc last.ty) (self "Owner") last.id
  let ownerDtor : Func := ⟨"~Owner", [receiver "Owner"], .void,
    .seq [.block [update member lastRef "=" 99]], false⟩
  let n := Expr.var (loc .int) "n"
  let owner : Param := ⟨"owner", .record "Owner", false⟩
  let decl := Stmt.decl owner (.construct (value owner.ty) "Owner" [n])
  let main : Func := ⟨"main", [], .int, .block [
    .seq [.decl ⟨"n", .int, false⟩ (int 0)],
    .attempt (.block [.seq [decl]]) [(some ⟨"caught", .int, false⟩,
      .block [.ret (some (.cast (value .int) "LValueToRValue" n))])],
    .ret (some (int 1))], false⟩
  { funcs := [leafCtor "First" firstRef, firstDtor, leafCtor "Last" lastRef, lastDtor,
              ownerCtor, ownerDtor, main]
    records := [{name := "First", fields := [firstRef], dtor := some "~First"},
                {name := "Last", fields := [lastRef], dtor := some "~Last"},
                {name := "Owner", fields := [first, last], dtor := some "~Owner"}] }

/-- The owner fails after both members complete. In the escape variant
    Last throws after updating the shared scalar. -/
def program (escape : Bool) := ownerProgram escape none

/-- The two argument-failure controls have zero or one completed leaf. -/
def early (second : Bool) := ownerProgram false (some second)

set_option maxRecDepth 32768 in
theorem caught : OutcomeOf (program false) (.normal 42) :=
  initial_sound (fuel := 137) (by decide +kernel)

set_option maxRecDepth 32768 in
theorem escaped : OutcomeOf (program true)
    (.terminated "exception escaped cleanup during unwinding") :=
  initial_sound (fuel := 83) (by decide +kernel)

end Theseus.RollbackExample

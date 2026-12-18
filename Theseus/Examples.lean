import Theseus.Explore

namespace Theseus.Examples
deriving instance DecidableEq for Outcome

private def intInfo : Info := ⟨.int, .prvalue, "example"⟩
private def locInfo : Info := {intInfo with cat := .lvalue}
private def literal (n : Int) := Expr.lit intInfo n
private def var (x : String) := Expr.var locInfo x
private def read (x : String) := Expr.cast intInfo "LValueToRValue" (var x)
private def add (x y : Expr) := Expr.binary intInfo "+" x y

def tiny : Program :=
  { funcs := [⟨"main", [], .int, .block [.ret (some (literal 42))], false⟩] }

/-- Declaration IDs for the parameter and the caller's x are distinct. -/
def aliasProgram (ref : Bool) : Program :=
  let bump : Func := ⟨"bump", [⟨"arg", .int, ref⟩], .int, .block [
    .eval (.binary locInfo "=" (var "arg") (add (read "arg") (literal 1))),
    .ret (some (read "arg"))], false⟩
  let actual := if ref then var "x" else read "x"
  let entry : Func := ⟨"main", [], .int, .block [
    .seq [.decl ⟨"x", .int, false⟩ (literal 40)],
    .seq [.decl ⟨"y", .int, false⟩ (.call intInfo "bump" [actual])],
    .ret (some (add (read "x") (read "y")))], false⟩
  { funcs := [bump, entry] }


theorem returns42 : OutcomeOf tiny (.normal 42) :=
  initial_sound (fuel := 10) (by decide +kernel)

theorem byReference : OutcomeOf (aliasProgram true) (.normal 82) :=
  initial_sound (fuel := 64) (by decide +kernel)

theorem byValue : OutcomeOf (aliasProgram false) (.normal 81) :=
  initial_sound (fuel := 64) (by decide +kernel)


private def objInfo (name : String) : Info := { intInfo with ty := .record name }

private def programWith (stmts : List Stmt) (records : List Record := []) : Program :=
  { funcs := [{ name := "main", params := [], result := .int, body := .block stmts }], records }

/-- The last value is read through two independently allocated member slots. -/
def nestedMember : Program :=
  let leaf := objInfo "Leaf"
  let owner := objInfo "Owner"
  let inner := Expr.aggregate leaf .braces [literal 42]
  let outer := Expr.aggregate owner .braces [inner]
  let part := Expr.member {leaf with cat := .lvalue} (.var {owner with cat := .lvalue} "o") "part"
  programWith [
    .decl ⟨"o", owner.ty, false⟩ outer,
    .ret (some (.cast intInfo "LValueToRValue" (.member locInfo part "n")))] [
      { name := "Leaf", fields := [⟨"n", .int, false⟩] },
      { name := "Owner", fields := [⟨"part", leaf.ty, false⟩] }]

def recordArray : Program :=
  let leaf := objInfo "Leaf"
  let arr := { intInfo with ty := Ty.array leaf.ty 2 }
  let elem := Expr.construct leaf "" []
  programWith [
    .block [.decl ⟨"a", arr.ty, false⟩ (.recordArray arr [elem] (some elem))],
    .ret (some (literal 42))] [{ name := "Leaf", fields := [] }]

def caught : Program :=
  let i := { intInfo with ty := Ty.void }
  let inner := Stmt.attempt (.block [.eval (.raise i (some (literal 42)))])
    [(some ⟨"ref", .int, true⟩, .block [.eval (.raise i none)])]
  programWith [.attempt (.block [inner])
    [(some ⟨"code", .int, false⟩, .block [.ret (some (read "code"))])]]

set_option maxRecDepth 8192 in
theorem nestedMember42 : OutcomeOf nestedMember (.normal 42) :=
  initial_sound (fuel := 96) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem recordArray42 : OutcomeOf recordArray (.normal 42) :=
  initial_sound (fuel := 96) (by decide +kernel)

theorem caught42 : OutcomeOf caught (.normal 42) :=
  initial_sound (fuel := 96) (by decide +kernel)


/-- A base pointer designates the base subobject. Virtual dispatch adjusts the
    receiver back to the enclosing derived object for the selected body. -/
def virtualProgram : Program :=
  let b := objInfo "Base"
  let d := objInfo "Derived"
  let recv : Param := ⟨"this", .ptr d.ty, false⟩
  let make := Expr.aggregate d .braces [.construct b "" []]
  let loc := Expr.var {d with cat := .lvalue} "obj"
  let base := Expr.baseCast {b with cat := .lvalue} [("Base", false)] loc
  let ptr := Expr.unary {b with ty := .ptr b.ty} "&" false base
  let call := Expr.call intInfo "virtual:base_f" [ptr]
  let prog := programWith [.decl ⟨"obj", d.ty, false⟩ make, .ret (some call)] [
    { name := "Base", fields := [], virtuals := [("f()", "base_f")] },
    { name := "Derived", fields := [⟨"base:Base", b.ty, false⟩], virtuals := [("f()", "derived_f")] }]
  let method : Func := ⟨"derived_f", [recv], .int, .ret (some (literal 42)), false⟩
  { prog with funcs := method :: prog.funcs }

set_option maxRecDepth 8192 in
theorem virtual42 : OutcomeOf virtualProgram (.normal 42) :=
  initial_sound (fuel := 96) (by decide +kernel)


/-- The format conversion rounds 16777217 to 16777216, even at a tie. -/
def rounded : Program :=
  let src := Expr.lit {intInfo with ty := .uint} 16777217
  let single := Expr.cast {intInfo with ty := .float32} "IntegralToFloating" src
  programWith [.ret (some (.cast intInfo "FloatingToIntegral" single))]

def constantCall : Program :=
  let fn : Func := ⟨"select<int>", [], .int, .ret (some
    (.cond intInfo (.isConstant {intInfo with ty := .bool}) (literal 40) (literal 2))), false⟩
  let call := Expr.specialization intInfo fn.name []
  let program := programWith [.constDecl ⟨"x", .int, false⟩ call,
    .ret (some (add (read "x") call))]
  { program with funcs := fn :: program.funcs, constantFns := [fn.name] }

def moduleStartup : Program :=
  let first : Global := ⟨⟨"module.state", .int, false⟩, literal 40, false⟩
  let seen : Global := ⟨⟨"seen", .int, false⟩, add (read "module.state") (literal 2), true⟩
  let program := programWith [.ret (some (read "seen"))]
  { program with moduleLink := some ⟨"counter", ["module.state"], [first], [seen]⟩ }

def standardArray : Program :=
  let i := {locInfo with ty := Ty.array .int 2}
  let a := Expr.var i "a"
  let second := Expr.arrayAt locInfo a (literal 1)
  programWith [
    .decl ⟨"a", i.ty, false⟩ (.initList i [literal 0, literal 41]),
    .arrayFor ⟨"x", .int, true⟩ a (.eval (.unary locInfo "++" false (var "x"))),
    .ret (some (.cast intInfo "LValueToRValue" second))]

def publication : Program :=
  programWith [.decl ⟨"data", .int, false⟩ (literal 0),
    .decl ⟨"result", .int, false⟩ (literal 0),
    .publish intInfo "data" "result" 42 true true, .ret (some (read "result"))]

theorem rounded32 : OutcomeOf rounded (.normal 16777216) :=
  initial_sound (fuel := 32) (by decide +kernel)

theorem constantCall42 : OutcomeOf constantCall (.normal 42) :=
  initial_sound (fuel := 64) (by decide +kernel)

theorem moduleStartup42 : OutcomeOf moduleStartup (.normal 42) :=
  initial_sound (fuel := 64) (by decide +kernel)

theorem standardArray42 : OutcomeOf standardArray (.normal 42) :=
  initial_sound (fuel := 80) (by decide +kernel)

theorem publication42 : OutcomeOf publication (.normal 42) :=
  initial_sound (fuel := 32) (by decide +kernel)

/-- The second explicit initializer observes the first store. The third
    element is omitted and therefore receives a zero. -/
def scalarMemberArray : Program :=
  let owner := objInfo "Owner"
  let arr := {locInfo with ty := Ty.array .int 3}
  let field : Param := ⟨"a", arr.ty, false⟩
  let ptr := {intInfo with ty := Ty.ptr owner.ty}
  let self := Expr.cast ptr "LValueToRValue" (.var {ptr with cat := .lvalue} "this")
  let atIndex := fun (obj : Expr) (n : Int) =>
    Expr.cast intInfo "LValueToRValue" (.arrayAt locInfo (.member arr obj "a") (literal n))
  let earlier := atIndex (.unary {owner with cat := .lvalue} "*" false self) 0
  let ctor : Func := ⟨"C", [⟨"this", ptr.ty, false⟩], .void,
    .fieldInit field (.initList arr [literal 41, add earlier (literal 1)]), false⟩
  let obj := Expr.var {owner with cat := .lvalue} "obj"
  let prog := programWith [
    .decl ⟨"obj", owner.ty, false⟩ (.construct owner "C" []),
    .ret (some (add (atIndex obj 1) (atIndex obj 2)))] [
      { name := "Owner", fields := [field] }]
  { prog with funcs := ctor :: prog.funcs }

/-- The second element of the last row throws after binding its reference.
    Only completed elements increment the counter during unwinding. -/
private def failedArrayProgram (matrix : Bool) : Program :=
  let leaf := objInfo "Leaf"
  let owner := objInfo "Owner"
  let arr := {intInfo with ty := Ty.array leaf.ty 2}
  let ref : Param := ⟨"ref", .int, true⟩
  let ptr := {intInfo with ty := Ty.ptr leaf.ty}
  let recv : Param := ⟨"this", ptr.ty, false⟩
  let self := Expr.cast ptr "LValueToRValue" (.var {ptr with cat := .lvalue} "this")
  let target := Expr.member locInfo (.unary {leaf with cat := .lvalue} "*" false self) "ref"
  let dtor : Func := ⟨"D", [recv], .void, .eval (.unary locInfo "++" false target), true⟩
  let ctor : Func := ⟨"C", [recv, ⟨"x", .int, true⟩], .void, .seq [
    .fieldInit ref (var "x"), .eval (.raise {intInfo with ty := .void} (some (literal 1)))], false⟩
  let good := Expr.aggregate leaf .braces [var "count"]
  let last := Expr.recordArray arr [good, .construct leaf "C" [var "count"]] none
  let list := if matrix then Expr.recordArray {arr with ty := .array arr.ty 2}
      [.recordArray arr [good, good] none, last] none else last
  let build := Expr.aggregate owner .braces [list]
  let prog := programWith [
    .decl ⟨"count", .int, false⟩ (literal (if matrix then 39 else 41)),
    .attempt (.block [.decl ⟨"obj", owner.ty, false⟩ build])
      [(none, .block [.ret (some (read "count"))])],
    .ret (some (literal 0))] [
      { name := "Leaf", fields := [ref], dtor := some "D" },
      { name := "Owner", fields := [⟨"a", list.info.ty, false⟩] }]
  { prog with funcs := ctor :: dtor :: prog.funcs }

def failedMemberArray := failedArrayProgram false
def failedMatrix := failedArrayProgram true

set_option maxRecDepth 32768 in
theorem failedMatrix42 : OutcomeOf failedMatrix (.normal 42) :=
  initial_sound (fuel := 256) (by decide +kernel)

set_option maxRecDepth 16384 in
theorem scalarMemberArray42 : OutcomeOf scalarMemberArray (.normal 42) :=
  initial_sound (fuel := 96) (by decide +kernel)

set_option maxRecDepth 16384 in
theorem failedMemberArray42 : OutcomeOf failedMemberArray (.normal 42) :=
  initial_sound (fuel := 128) (by decide +kernel)

/-- The generated copy constructor reads the source once. A subsequent
    store to the copy leaves the source array unchanged. -/
def copiedArray : Program :=
  let owner := objInfo "O"
  let field : Param := ⟨"v", .array .int 2, false⟩
  let arr := {locInfo with ty := field.ty}
  let access := fun (id : String) =>
    Expr.member arr (.var {owner with cat := .lvalue} id) field.id
  let item := fun (id : String) => Expr.arrayAt locInfo (access id) (literal 1)
  let fetch := fun (id : String) => Expr.cast intInfo "LValueToRValue" (item id)
  let copy : Func := ⟨"copy", [⟨"this", .ptr owner.ty, false⟩, ⟨"src", owner.ty, true⟩],
    .void, .arrayCopy intInfo field (access "src") none, false⟩
  let make := Expr.aggregate owner .braces [.initList arr [literal 0, literal 20]]
  let prog := programWith [
    .decl ⟨"x", owner.ty, false⟩ make,
    .decl ⟨"y", owner.ty, false⟩ (.construct owner "copy" [.var {owner with cat := .lvalue} "x"]),
    .eval (.binary locInfo "=" (item "y") (literal 22)),
    .ret (some (add (fetch "x") (fetch "y")))] [{ name := "O", fields := [field] }]
  { prog with funcs := copy :: prog.funcs }

set_option maxRecDepth 16384 in
theorem copiedArray42 : OutcomeOf copiedArray (.normal 42) :=
  initial_sound (fuel := 128) (by decide +kernel)

/-- A user-provided element constructor reads its scalar field *before*
    storing anything to it. Value-initializing the enclosing object has
    already set that field to zero. -/
def recursiveZero : Program :=
  let r := objInfo "R"
  let o := objInfo "O"
  let arr := {locInfo with ty := Ty.array r.ty 2}
  let field : Param := ⟨"rows", arr.ty, false⟩
  let ptr := {intInfo with ty := Ty.ptr r.ty}
  let self := Expr.cast ptr "LValueToRValue" (.var {ptr with cat := .lvalue} "this")
  let x := Expr.member locInfo (.unary {r with cat := .lvalue} "*" false self) "x"
  let elem : Func := ⟨"elem", [⟨"this", ptr.ty, false⟩], .void,
    .seq [.fieldDefault intInfo ⟨"x", .int, false⟩,
      .eval (.binary locInfo "+=" x (literal 42))], false⟩
  let init := Expr.cast r "CXXBindTemporaryExpr" (.construct r "elem" [])
  let parent : Func := ⟨"parent", [⟨"this", .ptr o.ty, false⟩], .void,
    .fieldInit field (.recordArray arr [init] (some init)), false⟩
  let rows := Expr.member arr (.var {o with cat := .lvalue} "obj") field.id
  let last := Expr.arrayAt {r with cat := .lvalue} rows (literal 1)
  let prog := programWith [
    .decl ⟨"obj", o.ty, false⟩ (.construct o "zero:parent" []),
    .ret (some (.cast intInfo "LValueToRValue" (.member locInfo last "x")))] [
      { name := "R", fields := [⟨"x", .int, false⟩] },
      { name := "O", fields := [field] }]
  { prog with funcs := parent :: elem :: prog.funcs }

set_option maxRecDepth 16384 in
theorem recursiveZero42 : OutcomeOf recursiveZero (.normal 42) :=
  initial_sound (fuel := 160) (by decide +kernel)

/-- A reference to a row aliases the existing elements. The omitted
    suffix of the other row is zero, independently of that alias. -/
def matrix : Program :=
  let owner := objInfo "M"
  let row := {locInfo with ty := Ty.array .int 2}
  let field : Param := ⟨"v", .array row.ty 2, false⟩
  let arr := {locInfo with ty := field.ty}
  let table := Expr.member arr (.var {owner with cat := .lvalue} "m") field.id
  let atRow := fun (j : Int) => Expr.arrayAt row table (literal j)
  let atCell := fun (r : Expr) (j : Int) => Expr.arrayAt locInfo r (literal j)
  let get := fun (r : Int) (j : Int) => Expr.cast intInfo "LValueToRValue" (atCell (atRow r) j)
  let init := Expr.recordArray arr [.initList row [literal 20], .initList row [literal 21]] none
  programWith [
    .decl ⟨"m", owner.ty, false⟩ (.aggregate owner .braces [init]),
    .decl ⟨"r", row.ty, true⟩ (atRow 1),
    .eval (.unary locInfo "++" false (atCell (.var row "r") 0)),
    .ret (some (add (get 0 0) (add (get 1 0) (get 0 1))))] [{ name := "M", fields := [field] }]

set_option maxRecDepth 16384 in
theorem matrix42 : OutcomeOf matrix (.normal 42) :=
  initial_sound (fuel := 160) (by decide +kernel)

/-- A runtime first bound of three overrides the one explicit row.
    The last row comes from the repeated zero initializer. -/
def heapMatrix : Program :=
  let row := {locInfo with ty := Ty.array .int 2}
  let whole := {intInfo with ty := Ty.array row.ty 1}
  let ptr := {intInfo with ty := Ty.ptr row.ty}
  let p := Expr.cast ptr "LValueToRValue" (.var {ptr with cat := .lvalue} "p")
  let get := fun (j : Int) =>
    Expr.cast intInfo "LValueToRValue" (.arrayAt locInfo (.binary row "[]" p (literal j)) (literal 1))
  let list := Expr.recordArray whole [.initList row [literal 1, literal 42]] (some (.initList row []))
  programWith [
    .decl ⟨"n", .int, false⟩ (literal 3),
    .decl ⟨"p", ptr.ty, false⟩ (.newObj ptr (some (read "n")) (some list)),
    .decl ⟨"sum", .int, false⟩ (add (get 0) (get 2)),
    .eval (.deleteObj {intInfo with ty := .void} true p),
    .ret (some (read "sum"))]

set_option maxRecDepth 16384 in
theorem heapMatrix42 : OutcomeOf heapMatrix (.normal 42) :=
  initial_sound (fuel := 160) (by decide +kernel)

/-- Materialization produces two distinct scalar cells, and direct
    reference binding keeps both alive beyond the initializer scope. -/
def arrayTemporary : Program :=
  let arr := {locInfo with ty := Ty.array .int 2}
  let tmp := Expr.extended arr
    (.initList {arr with cat := .prvalue} [literal 0, literal 42])
  programWith [
    .decl ⟨"a", arr.ty, true⟩ (.cleanup arr tmp),
    .ret (some (.cast intInfo "LValueToRValue" (.arrayAt locInfo (.var arr "a") (literal 1))))]

set_option maxRecDepth 16384 in
theorem arrayTemporary42 : OutcomeOf arrayTemporary (.normal 42) :=
  initial_sound (fuel := 48) (by decide +kernel)

/-- An automatic scalar is writable immediately. The array's next clause
    may read the completed first element, while its own cell is still pending. -/
def localArray (early : Bool) : Program :=
  let arr := {locInfo with ty := Ty.array .int 2}
  let atCell := fun j => Expr.arrayAt locInfo (.var arr "a") (literal j)
  let get := fun j => Expr.cast intInfo "LValueToRValue" (atCell j)
  let first := if early then
      Expr.cast intInfo "LValueToRValue" (.binary locInfo "=" (atCell 1) (literal 20))
    else literal 20
  programWith [
    .uninit intInfo ⟨"n", .int, false⟩,
    .arrayDecl ⟨"a", arr.ty, false⟩
      (.initList {arr with cat := .prvalue} [first, add (get 0) (literal 2)]),
    .eval (.binary locInfo "=" (var "n") (add (get 0) (get 1))),
    .ret (some (read "n"))]

set_option maxRecDepth 16384 in
theorem localArray42 : OutcomeOf (localArray false) (.normal 42) :=
  initial_sound (fuel := 96) (by decide +kernel)

set_option maxRecDepth 16384 in
theorem localArrayEarly : OutcomeOf (localArray true)
    (.fault (.ub "example: array element outside its lifetime")) :=
  initial_sound (fuel := 96) (by decide +kernel)

/-- One cell can be written without supplying any value to its sibling.
    Default initialization and the first assignment are separate actions. -/
def vacuousCells (neighbor : Bool) : Program :=
  let ty := Ty.array .int 2
  let arr := {locInfo with ty}
  let cell := fun j => Expr.arrayAt locInfo (.var arr "a") (literal j)
  programWith [
    .uninit arr ⟨"a", ty, false⟩,
    .eval (.binary locInfo "=" (cell 0) (literal 42)),
    .ret (some (.cast intInfo "LValueToRValue" (cell (if neighbor then 1 else 0))))]

theorem vacuousCells42 : OutcomeOf (vacuousCells false) (.normal 42) :=
  initial_sound (fuel := 64) (by decide +kernel)

theorem vacuousNeighbor : OutcomeOf (vacuousCells true)
    (.fault (.ub "example: read of indeterminate value")) :=
  initial_sound (fuel := 64) (by decide +kernel)

/-- [basic.scope.pdecl]/1. The inner x already hides the live outer x.
    Its allocated storage does not yet supply a value. -/
def shadowedInitializer : Program :=
  programWith [.decl ⟨"x", .int, false⟩ (literal 42),
    .block [.decl ⟨"x", .int, false⟩ (read "x")], .ret (some (read "x"))]

theorem shadowedInitializerUB : OutcomeOf shadowedInitializer
    (.fault (.ub "example: object outside its lifetime")) :=
  initial_sound (fuel := 48) (by decide +kernel)

/-- [intro.execution]/5, [class.temporary]/4. Even when the first operand
    of a comma expression creates a temporary, its destructor observes the
    scalar after initialization. A premature store would be a fault. -/
def scalarCleanup : Program :=
  let guard := objInfo "Guard"
  let ptr := {intInfo with ty := Ty.ptr .int}
  let recv := {intInfo with ty := Ty.ptr guard.ty}
  let self := Expr.cast recv "LValueToRValue" (.var {recv with cat := .lvalue} "this")
  let field := Expr.member {ptr with cat := .lvalue}
    (.unary {guard with cat := .lvalue} "*" false self) "p"
  let target := Expr.unary locInfo "*" false (.cast ptr "LValueToRValue" field)
  let dtor : Func := ⟨"D", [⟨"this", recv.ty, false⟩], .void,
    .eval (.binary locInfo "+=" target (literal 2)), true⟩
  let tmp := Expr.aggregate guard .braces [.unary ptr "&" false (var "x")]
  let init := Expr.cleanup intInfo (.binary intInfo "," tmp (literal 40))
  let p := programWith [.decl ⟨"x", .int, false⟩ init, .ret (some (read "x"))]
    [{ name := "Guard", fields := [⟨"p", ptr.ty, false⟩], dtor := some "D" }]
  {p with funcs := dtor :: p.funcs}

set_option maxRecDepth 16384 in
theorem scalarCleanup42 : OutcomeOf scalarCleanup (.normal 42) :=
  initial_sound (fuel := 112) (by decide +kernel)

/-- A nested aggregate has one identity before, during and after its
    initialization. A pointer saved by its sibling denotes that identity. -/
def nestedDestination : Program :=
  let pair := objInfo "Pair"
  let box := objInfo "Box"
  let ptr := {intInfo with ty := Ty.ptr pair.ty}
  let obj := Expr.var {box with cat := .lvalue} "x"
  let cell := Expr.member {pair with cat := .lvalue} obj "cell"
  let saved := Expr.cast ptr "LValueToRValue" (.member {ptr with cat := .lvalue} obj "saved")
  let through := Expr.unary {pair with cat := .lvalue} "*" false saved
  let first := Expr.cast intInfo "LValueToRValue" (.member locInfo cell "a")
  let inner := Expr.aggregate pair .braces [literal 40, add first (literal 2)]
  let outer := Expr.aggregate box .braces [.unary ptr "&" false cell, inner]
  programWith [.decl ⟨"x", box.ty, false⟩ outer,
    .ret (some (.cast intInfo "LValueToRValue" (.member locInfo through "b")))] [
      { name := "Pair", fields := [⟨"a", .int, false⟩, ⟨"b", .int, false⟩] },
      { name := "Box", fields := [⟨"saved", ptr.ty, false⟩, ⟨"cell", pair.ty, false⟩] }]

set_option maxRecDepth 16384 in
theorem nestedDestination42 : OutcomeOf nestedDestination (.normal 42) :=
  initial_sound (fuel := 128) (by decide +kernel)

/-- A derived-to-base conversion supplies the address of the destination
    as an argument to that base's own constructor. -/
def baseSelf : Program :=
  let b := objInfo "B"
  let d := objInfo "D"
  let ptr := fun (c : Info) => {c with ty := Ty.ptr c.ty}
  let pointer := fun (c : Info) (x : String) =>
    Expr.cast (ptr c) "LValueToRValue" (.var {ptr c with cat := .lvalue} x)
  let field : Param := ⟨"base:B", b.ty, false⟩
  let n : Param := ⟨"n", .int, false⟩
  let eq := Expr.binary {intInfo with ty := .bool} "==" (pointer b "p") (pointer b "this")
  let base : Func := ⟨"B", [⟨"this", (ptr b).ty, false⟩, ⟨"p", (ptr b).ty, false⟩],
    .void, .fieldInit n (.cond intInfo eq (literal 42) (literal 1)), false⟩
  let arg := Expr.baseCast (ptr b) [("B", false)] (pointer d "this")
  let derived : Func := ⟨"D", [⟨"this", (ptr d).ty, false⟩], .void,
    .fieldInit field (.construct b "B" [arg]), false⟩
  let obj := Expr.var {d with cat := .lvalue} "obj"
  let sub := Expr.baseCast {b with cat := .lvalue} [("B", false)] obj
  let body := programWith [
    .decl ⟨"obj", d.ty, false⟩ (.construct d "D" []),
    .ret (some (.cast intInfo "LValueToRValue" (.member locInfo sub "n")))] [
      { name := "B", fields := [n] }, { name := "D", fields := [field] }]
  { body with funcs := base :: derived :: body.funcs }

set_option maxRecDepth 16384 in
theorem baseSelf42 : OutcomeOf baseSelf (.normal 42) :=
  initial_sound (fuel := 128) (by decide +kernel)

/-- The first formal parameter supplies the result. Either post-increment can run first. -/
def argumentChoice : Program :=
  let first : Func := ⟨"first", [⟨"a", .int, false⟩, ⟨"b", .int, false⟩],
    .int, .ret (some (read "a")), false⟩
  let post := Expr.unary intInfo "++" true (var "i")
  let p := programWith [.decl ⟨"i", .int, false⟩ (literal 0),
    .ret (some (.call intInfo "first" [post, post]))]
  {p with funcs := first :: p.funcs}

set_option maxRecDepth 32768 in
/-- An exact statement over *all* relational executions of this AST.
    The finite search supplies evidence that no branch was cut off. -/
theorem argumentChoice_iff (o : Outcome) :
    OutcomeOf argumentChoice o ↔ o = .normal 0 ∨ o = .normal 1 := by
  have hc : (explore argumentChoice 128 64 2).complete = true := by decide +kernel
  have hs : (explore argumentChoice 128 64 2).outcomes = [.normal 0, .normal 1] := by decide +kernel
  rw [← explore_iff hc, hs]
  simp

/-- The buffer finishes destruction before the observer. Re-forming the
    address through the saved pointer does not read the former object. -/
def retainedAddress : Program :=
  let buffer := objInfo "B"
  let observer := objInfo "A"
  let owner := objInfo "D"
  let ptr := {intInfo with ty := Ty.ptr buffer.ty}
  let recv := {intInfo with ty := Ty.ptr observer.ty}
  let self := Expr.cast recv "LValueToRValue" (.var {recv with cat := .lvalue} "this")
  let obj := Expr.unary {observer with cat := .lvalue} "*" false self
  let saved := Expr.cast ptr "LValueToRValue" (.member {ptr with cat := .lvalue} obj "p")
  let addr := Expr.unary ptr "&" false (.unary {buffer with cat := .lvalue} "*" false saved)
  let equal := Expr.binary {intInfo with ty := .bool} "==" addr saved
  let dtor : Func := ⟨"observe", [⟨"this", recv.ty, false⟩], .void,
    .eval (.binary locInfo "=" (.member locInfo obj "out")
      (.cond intInfo equal (literal 42) (literal 1))), true⟩
  let d := Expr.var {owner with cat := .lvalue} "d"
  let b := Expr.member {buffer with cat := .lvalue} d "b"
  let first := Expr.aggregate observer .braces [.unary ptr "&" false b, var "n"]
  let init := Expr.aggregate owner .braces [first, .construct buffer "" []]
  let p := programWith [.decl ⟨"n", .int, false⟩ (literal 0),
    .block [.decl ⟨"d", owner.ty, false⟩ init], .ret (some (read "n"))] [
      { name := "B", fields := [] },
      { name := "A", fields := [⟨"p", ptr.ty, false⟩, ⟨"out", .int, true⟩], dtor := some "observe" },
      { name := "D", fields := [⟨"a", observer.ty, false⟩, ⟨"b", buffer.ty, false⟩] }]
  {p with funcs := dtor :: p.funcs}

set_option maxRecDepth 32768 in
theorem retainedAddress42 : OutcomeOf retainedAddress (.normal 42) :=
  initial_sound (fuel := 160) (by decide +kernel)

/-- Whole-array arithmetic has extent one. Evaluating either operand
    first can allocate its cached view first without changing the set. -/
def wholeArrayComparison : Program :=
  let arr := {locInfo with ty := Ty.array .int 1}
  let ptr := {intInfo with ty := Ty.ptr arr.ty}
  let declare := fun id => Stmt.arrayDecl ⟨id, arr.ty, false⟩
    (.initList {arr with cat := .prvalue} [])
  let addr := fun id => Expr.unary ptr "&" false (.var arr id)
  let past := Expr.binary ptr "+" (addr "a") (literal 1)
  let cmp := Expr.binary {intInfo with ty := .bool} "==" past (addr "b")
  programWith [declare "a", declare "b", .ret (some (.cast intInfo "IntegralCast" cmp))]

set_option maxRecDepth 32768 in
theorem wholeArrayComparison_iff (o : Outcome) :
    OutcomeOf wholeArrayComparison o ↔ o = .normal 0 ∨ o = .normal 1 := by
  have hc : (explore wholeArrayComparison 512 96 2).complete = true := by decide +kernel
  have hs : (explore wholeArrayComparison 512 96 2).outcomes =
      [.normal 0, .normal 1, .normal 0, .normal 1,
       .normal 0, .normal 1, .normal 0, .normal 1] := by decide +kernel
  rw [← explore_iff hc, hs]
  simp [or_left_comm, or_comm]

/-- Reusing the same slot twice preserves a reference bound before
    either replacement. An intervening pseudo-destructor ends access. -/
def replacedInt (restore : Bool) : Program :=
  let ptr := {intInfo with ty := Ty.ptr .int}
  let unit := {intInfo with ty := Ty.void}
  let before := [Stmt.decl ⟨"x", .int, false⟩ (literal 7),
    .decl ⟨"alias", .int, true⟩ (var "x"), .eval (.endInt unit "x")]
  let replacements := if restore then
    [Stmt.eval (.place ptr "x" (some (literal 40))), .eval (.place ptr "x" (some (literal 42)))] else []
  programWith (before ++ replacements ++ [.ret (some (read "alias"))])

theorem replacement42 : OutcomeOf (replacedInt true) (.normal 42) :=
  initial_sound (fuel := 64) (by decide +kernel)

theorem endedAlias : OutcomeOf (replacedInt false)
    (.fault (.ub "example: object outside its lifetime")) :=
  initial_sound (fuel := 64) (by decide +kernel)

/-- The initializer changes another local, then throws before the
    placement store. The handler can retry at the same coordinate
    using that side effect, the exception and a previously saved copy. -/
def placementRetry (retry : Bool) : Program :=
  let ptr := {intInfo with ty := Ty.ptr .int}
  let fail := Expr.raise {intInfo with ty := .void} (some (literal 34))
  let init := Expr.binary intInfo "," (.unary locInfo "++" false (var "n"))
    (.binary intInfo "," fail (literal 0))
  let replacement := Expr.place ptr "x" (some (add (add (read "saved") (read "i")) (read "n")))
  let result := if retry then
      Expr.cast intInfo "LValueToRValue" (.unary locInfo "*" false replacement)
    else read "x"
  programWith [
    .decl ⟨"x", .int, false⟩ (literal 7),
    .decl ⟨"saved", .int, false⟩ (read "x"),
    .decl ⟨"n", .int, false⟩ (literal 0),
    .attempt (.block [.eval (.place ptr "x" (some init))])
      [(some ⟨"i", .int, false⟩, .block [.ret (some result)])],
    .ret (some (literal 1))]

set_option maxRecDepth 16384 in
theorem placementRetry42 : OutcomeOf (placementRetry true) (.normal 42) :=
  initial_sound (fuel := 160) (by decide +kernel)

set_option maxRecDepth 16384 in
theorem failedPlacement : OutcomeOf (placementRetry false)
    (.fault (.ub "example: object outside its lifetime")) :=
  initial_sound (fuel := 112) (by decide +kernel)

def placementRead : Program :=
  let ptr := {intInfo with ty := Ty.ptr .int}
  programWith [.decl ⟨"x", .int, false⟩ (literal 42),
    .decl ⟨"ref", .int, true⟩ (var "x"), .eval (.place ptr "x" (some (read "ref")))]

theorem placementReadUB : OutcomeOf placementRead
    (.fault (.ub "example: object outside its lifetime")) :=
  initial_sound (fuel := 48) (by decide +kernel)

/-- [expr.new]/22.1. A reference bound to the original object can
    supply the first value of its transparently replacing successor. -/
def defaultPlacement (write : Bool) : Program :=
  let ptr := {intInfo with ty := Ty.ptr .int}
  let start := [Stmt.decl ⟨"x", .int, false⟩ (literal 7),
    .decl ⟨"alias", .int, true⟩ (var "x"),
    .decl ⟨"p", ptr.ty, false⟩ (.place ptr "x" none)]
  let first := if write then [Stmt.eval (.binary locInfo "=" (var "alias") (literal 42))] else []
  let p := Expr.cast ptr "LValueToRValue" (.var {ptr with cat := .lvalue} "p")
  programWith (start ++ first ++ [.ret (some (.cast intInfo "LValueToRValue" (.unary locInfo "*" false p)))])

theorem defaultPlacement42 : OutcomeOf (defaultPlacement true) (.normal 42) :=
  initial_sound (fuel := 64) (by decide +kernel)

theorem defaultPlacementUB : OutcomeOf (defaultPlacement false)
    (.fault (.ub "example: read of indeterminate value")) :=
  initial_sound (fuel := 64) (by decide +kernel)

/-- A conditional selects a reference once. Even after the flag changes,
    explicit destruction and both attempts must select the original slot.
    A wrong selection would leave a different sum or access a dead object. -/
def referencePlacement (left : Bool) : Program :=
  let ptr := {intInfo with ty := Ty.ptr .int}
  let unit := {intInfo with ty := Ty.void}
  let flag := {intInfo with ty := Ty.bool}
  let flagLoc := Expr.var {flag with cat := .lvalue} "left"
  let choice := Expr.cond locInfo (.cast flag "LValueToRValue" flagLoc) (var "x") (var "y")
  let fail := Expr.binary intInfo "," (.raise unit (some (literal 40))) (literal 0)
  programWith [
    .decl ⟨"x", .int, false⟩ (literal 7), .decl ⟨"y", .int, false⟩ (literal 2),
    .decl ⟨"left", .bool, false⟩ (.lit flag (if left then 1 else 0)),
    .decl ⟨"selected", .int, true⟩ choice,
    .decl ⟨"alias", .int, true⟩ (var "selected"),
    .eval (.binary {flag with cat := .lvalue} "=" flagLoc (.lit flag (if left then 0 else 1))),
    .eval (.endInt unit "alias"),
    .attempt (.block [.eval (.place ptr "selected" (some fail))])
      [(some ⟨"code", .int, false⟩, .block [.eval (.place ptr "alias" (some (read "code")))])],
    .ret (some (add (read "x") (read "y")))]

set_option maxRecDepth 16384 in
theorem referencePlacement_result (left : Bool) :
    OutcomeOf (referencePlacement left) (.normal (if left then 42 else 47)) := by
  cases left <;> exact initial_sound (fuel := 160) (by decide +kernel)

/-- Change a field through the first handler. Rethrowing into an outer
    reference handler must expose the same live exception object. -/
def classRethrow : Program :=
  let e := objInfo "E"
  let unit := {intInfo with ty := Ty.void}
  let field := fun id => Expr.member locInfo (.var {e with cat := .lvalue} id) "n"
  let readField := fun id => Expr.cast intInfo "LValueToRValue" (field id)
  let make := Expr.aggregate e .braces [literal 41]
  let inner := Stmt.attempt (.block [.eval (.cleanup unit (.raise unit (some make)))])
    [(some ⟨"x", e.ty, true⟩, .block [
      .eval (.binary locInfo "=" (field "x") (add (readField "x") (literal 1))),
      .eval (.raise unit none)])]
  programWith [.attempt (.block [inner])
    [(some ⟨"y", e.ty, true⟩, .block [.ret (some (readField "y"))])]]
    [{name := "E", fields := [⟨"n", .int, false⟩]}]

set_option maxRecDepth 16384 in
theorem classRethrow42 : OutcomeOf classRethrow (.normal 42) :=
  initial_sound (fuel := 144) (by decide +kernel)

/-- A destructor throwing on normal handler exit can still reach the
    surrounding handler and cancel the original return. -/
def exceptionReturn : Program :=
  let e := objInfo "E"
  let unit := {intInfo with ty := Ty.void}
  let make := Expr.aggregate e .braces []
  let inner := Stmt.attempt (.block [.eval (.cleanup unit (.raise unit (some make)))])
    [(none, .block [.ret (some (literal 1))])]
  let p := programWith [.attempt (.block [inner])
    [(some ⟨"n", .int, false⟩, .block [.ret (some (read "n"))])]]
    [{name := "E", fields := [], dtor := some "~E"}]
  let dtor : Func := ⟨"~E", [⟨"this", .ptr e.ty, false⟩], .void,
    .block [.eval (.raise unit (some (literal 42)))], false⟩
  { p with funcs := dtor :: p.funcs }

set_option maxRecDepth 16384 in
theorem exceptionReturn42 : OutcomeOf exceptionReturn (.normal 42) :=
  initial_sound (fuel := 144) (by decide +kernel)

/-- The result of g is an alias. The independent h may write through it
    before f reads it. In the reverse order g increments the value of h. -/
def nestedCalls : Program :=
  let g : Func := ⟨"g", [⟨"a", .int, true⟩], .int, .block [
    .eval (.unary locInfo "++" false (var "a")), .ret (some (var "a"))], false⟩
  let f : Func := ⟨"f", [⟨"b", .int, true⟩], .int, .ret (some (read "b")), false⟩
  let h : Func := ⟨"h", [⟨"c", .int, true⟩], .int, .block [
    .eval (.binary locInfo "=" (var "c") (literal 5)), .ret (some (literal 0))], false⟩
  let lhs := Expr.call intInfo "f" [.call locInfo "g" [var "i"]]
  let rhs := Expr.call intInfo "h" [var "i"]
  let p := programWith [.decl ⟨"i", .int, false⟩ (literal 0), .ret (some (add lhs rhs))]
  { p with funcs := g :: f :: h :: p.funcs }

set_option maxRecDepth 32768 in
theorem nestedCalls_iff (o : Outcome) :
    OutcomeOf nestedCalls o ↔ o = .normal 1 ∨ o = .normal 5 ∨ o = .normal 6 := by
  have hc : (explore nestedCalls 1024 128 3).complete = true := by decide +kernel
  have hs : (explore nestedCalls 1024 128 3).outcomes =
      [.normal 1, .normal 6, .normal 6, .normal 1, .normal 5, .normal 6] := by decide +kernel
  rw [← explore_iff hc, hs]
  simp [or_left_comm, or_comm]

/-- Both fields have type int. After two changes only the most recent
    member is readable, including through the original owner name. -/
def unionProgram (last : String) : Program :=
  let i := objInfo "U"
  let fields : List Param := [⟨"x", .int, false⟩, ⟨"y", .int, false⟩]
  let get := Expr.unionRead intInfo "u"
  programWith [
    .unionDecl i ⟨"u", i.ty, false⟩ fields (some ("y", literal 39)),
    .unionAssign locInfo "u" "x" (add (get "y") (literal 1)),
    .unionAssign locInfo "u" "y" (add (get "x") (literal 2)),
    .ret (some (get last))]

theorem unionSwitch42 : OutcomeOf (unionProgram "y") (.normal 42) :=
  initial_sound (fuel := 64) (by decide +kernel)

theorem unionInactive : OutcomeOf (unionProgram "x")
    (.fault (.ub "example: read of inactive union member")) :=
  initial_sound (fuel := 64) (by decide +kernel)

/-- A failed RHS cannot activate its destination. -/
def unionThrow : Program :=
  let i := objInfo "U"
  let fields : List Param := [⟨"x", .int, false⟩, ⟨"y", .int, false⟩]
  let fail : Func := ⟨"fail", [], .int, .block [
    .eval (.raise {intInfo with ty := .void} (some (literal 2)))], false⟩
  let p := programWith [
    .unionDecl i ⟨"u", i.ty, false⟩ fields (some ("x", literal 40)),
    .attempt (.block [.unionAssign locInfo "u" "y" (.call intInfo "fail" [])])
      [(some ⟨"n", .int, false⟩, .block [
        .ret (some (add (.unionRead intInfo "u" "x") (read "n")))])]]
  {p with funcs := fail :: p.funcs}

set_option maxRecDepth 8192 in
theorem unionThrow42 : OutcomeOf unionThrow (.normal 42) :=
  initial_sound (fuel := 96) (by decide +kernel)

/-- The first call increments i and returns it by reference. A sibling
    writes 5. The throwing parent receives a snapshot. The tens digit
    records i at the catch and the units digit records that snapshot. -/
def capturedArgument : Program :=
  let g : Func := ⟨"g", [⟨"a", .int, true⟩], .int, .block [
    .eval (.unary locInfo "++" false (var "a")), .ret (some (var "a"))], false⟩
  let f : Func := ⟨"f", [⟨"b", .int, false⟩], .int,
    .eval (.raise {intInfo with ty := .void} (some (read "b"))), false⟩
  let h : Func := ⟨"h", [⟨"c", .int, true⟩], .int, .block [
    .eval (.binary locInfo "=" (var "c") (literal 5)), .ret (some (literal 0))], false⟩
  let load := Expr.cast intInfo "LValueToRValue" (.call locInfo "g" [var "i"])
  let sum := add (.call intInfo "f" [load]) (.call intInfo "h" [var "i"])
  let handler := Stmt.block [
    .eval (.binary locInfo "*=" (var "i") (literal 10)),
    .eval (.binary locInfo "+=" (var "i") (read "n")), .ret (some (read "i"))]
  let p := programWith [.decl ⟨"i", .int, false⟩ (literal 0),
    .attempt (.block [.ret (some sum)]) [(some ⟨"n", .int, false⟩, handler)]]
  {p with funcs := g :: f :: h :: p.funcs}

set_option maxRecDepth 32768 in
theorem capturedArgument_iff (o : Outcome) :
    OutcomeOf capturedArgument o ↔
      o = .normal 11 ∨ o = .normal 51 ∨ o = .normal 55 ∨ o = .normal 66 := by
  have hc : (explore capturedArgument 2048 180 4).complete = true := by decide +kernel
  have hs : (explore capturedArgument 2048 180 4).outcomes =
      [.normal 11, .normal 66, .normal 66, .normal 11, .normal 51, .normal 55, .normal 66] := by
    decide +kernel
  rw [← explore_iff hc, hs]
  simp [or_left_comm, or_comm]

/-- A braced reference member binds either directly to 42 or to a
    reference returned by a function. Only the direct binding extends
    the argument's lifetime to that of the outer reference. -/
def recursiveBinding (direct : Bool) : Program :=
  let r := objInfo "R"
  let ref := {r with cat := .lvalue}
  let id : Func := ⟨"id", [⟨"x", .int, true⟩], .int, .ret (some (var "x")), false⟩
  let field := if direct then Expr.extended locInfo (literal 42)
    else .call locInfo "id" [.cast locInfo "MaterializeTemporaryExpr" (literal 42)]
  let make := Expr.aggregate r .braces [field]
  let p := programWith [
    .decl ⟨"r", r.ty, true⟩ (.cleanup ref (.extended ref make)),
    .ret (some (.cast intInfo "LValueToRValue" (.member locInfo (.var ref "r") "value")))]
    [{ name := "R", fields := [⟨"value", .int, true⟩] }]
  {p with funcs := id :: p.funcs}

set_option maxRecDepth 16384 in
theorem recursiveBinding42 : OutcomeOf (recursiveBinding true) (.normal 42) :=
  initial_sound (fuel := 128) (by decide +kernel)

set_option maxRecDepth 16384 in
theorem expiredArgument : OutcomeOf (recursiveBinding false)
    (.fault (.ub "example: object outside its lifetime")) :=
  initial_sound (fuel := 128) (by decide +kernel)

/-- An explicit same-type prvalue and the selected conditional arm
    initialize the same destination. Exactly one referent is evaluated. -/
def prvalueResult (test : Int) : Program :=
  let r := objInfo "R"
  let make := fun n => Expr.cast r "NoOp"
    (.aggregate r .braces [.extended locInfo (literal n)])
  let name := Expr.var {r with cat := .lvalue} "x"
  programWith [
    .decl ⟨"x", r.ty, false⟩ (.cleanup r (.cond r (literal test) (make 42) (make 7))),
    .ret (some (.cast intInfo "LValueToRValue" (.member locInfo name "a")))]
    [{ name := "R", fields := [⟨"a", .int, true⟩] }]

set_option maxRecDepth 16384 in
theorem prvalueSelected :
    OutcomeOf (prvalueResult 1) (.normal 42) ∧ OutcomeOf (prvalueResult 0) (.normal 7) :=
  ⟨initial_sound (fuel := 128) (by decide +kernel),
   initial_sound (fuel := 128) (by decide +kernel)⟩

/-- The same reference declarator may select an existing lvalue, a
    lifetime-extended temporary or an ordinary argument returned by alias.
    The last path has no marks even though the initializer owns storage. -/
def selectedReference (choice : Int) : Program :=
  let id : Func := ⟨"id", [⟨"x", .int, true⟩], .int, .ret (some (var "x")), false⟩
  let argument := Expr.cast locInfo "MaterializeTemporaryExpr" (literal 9)
  let existing := Expr.cond locInfo (literal choice) (var "local")
    (.call locInfo "id" [argument])
  let select := Expr.cond locInfo (.binary intInfo "==" (literal choice) (literal 2))
    (.extended locInfo (literal 42)) existing
  let p := programWith [
    .decl ⟨"local", .int, false⟩ (literal 7),
    .decl ⟨"ref", .int, true⟩ (.cleanup locInfo select),
    .ret (some (read "ref"))]
  {p with funcs := id :: p.funcs}

set_option maxRecDepth 16384 in
theorem selectedReference_live :
    OutcomeOf (selectedReference 2) (.normal 42) ∧ OutcomeOf (selectedReference 1) (.normal 7) :=
  ⟨initial_sound (fuel := 128) (by decide +kernel),
   initial_sound (fuel := 128) (by decide +kernel)⟩

set_option maxRecDepth 16384 in
theorem selectedReference_expired : OutcomeOf (selectedReference 0)
    (.fault (.ub "example: object outside its lifetime")) :=
  initial_sound (fuel := 128) (by decide +kernel)

/-- A direct parenthesized reference element has a shorter lifetime
    than its enclosing result even when the outer reference extends it. -/
def parenReference : Program :=
  let r := objInfo "R"
  let ref := {r with cat := .lvalue}
  let field := Expr.cast locInfo "MaterializeTemporaryExpr" (literal 42)
  let make := Expr.aggregate r .parens [field]
  programWith [
    .decl ⟨"r", r.ty, true⟩ (.cleanup ref (.extended ref make)),
    .ret (some (.cast intInfo "LValueToRValue" (.member locInfo (.var ref "r") "value")))]
    [{ name := "R", fields := [⟨"value", .int, true⟩] }]

set_option maxRecDepth 16384 in
theorem parenReference_expired : OutcomeOf parenReference
    (.fault (.ub "example: object outside its lifetime")) :=
  initial_sound (fuel := 128) (by decide +kernel)

/-- The second initializer reads a completed first field. The form
    selects the value-initialized suffix even with a braced entry present. -/
def parenFields : Program :=
  let i := objInfo "R"
  let loc := {i with cat := .lvalue}
  let field := fun name => Expr.cast intInfo "LValueToRValue" (.member locInfo (.var loc "r") name)
  let x : Param := ⟨"x", .int, false⟩
  let y : Param := ⟨"y", .int, false⟩
  let z : Param := ⟨"z", .int, false⟩
  let init := Expr.aggregate i .parens [literal 40, add (field "x") (literal 2)]
  programWith [
    .decl ⟨"r", i.ty, false⟩ init,
    .ret (some (add (field "y") (field "z")))]
    [{ name := "R", fields := [x, y, z], aggregateTails :=
       [((.braces, 2), [(z, literal 0)]), ((.parens, 2), [(z, literal 0)])] }]

set_option maxRecDepth 16384 in
theorem parenFields42 : OutcomeOf parenFields (.normal 42) :=
  initial_sound (fuel := 128) (by decide +kernel)

/-- A bad length skips the throwing initializer. A good length reaches
    it. Only the length exception bypasses the integral handler. -/
def arrayLength (n : Int) : Program :=
  let unit := {intInfo with ty := .void}
  let ptr := {intInfo with ty := .ptr .int}
  let arr := {intInfo with ty := .array .int 1}
  let fail : Func := ⟨"fail", [], .int, .block [.eval (.raise unit (some (literal 7)))], false⟩
  let init := Expr.initList arr [.call intInfo "fail" []]
  let e := Expr.newObj ptr (some (read "n")) (some init)
  let p := programWith [
    .decl ⟨"n", .int, false⟩ (literal n),
    .attempt (.block [.eval e]) [
      (some ⟨"i", .int, false⟩, .block [.ret (some (read "i"))]),
      (none, .block [.ret (some (literal 42))])]]
  {p with funcs := fail :: p.funcs}

set_option maxRecDepth 16384 in
theorem arrayLength42 :
    OutcomeOf (arrayLength 0) (.normal 42) ∧ OutcomeOf (arrayLength (-1)) (.normal 42) ∧
    OutcomeOf (arrayLength 1) (.normal 7) :=
  ⟨initial_sound (fuel := 96) (by decide +kernel),
   initial_sound (fuel := 96) (by decide +kernel),
   initial_sound (fuel := 96) (by decide +kernel)⟩

/-- The runtime extent is three and the supplied prefix has length two.
    The pointer remains valid after the initializer scope exits. -/
def heapPrefix : Program :=
  let ptr := {intInfo with ty := .ptr .int}
  let arr := {intInfo with ty := .array .int 2}
  let p := Expr.cast ptr "LValueToRValue" (.var {ptr with cat := .lvalue} "p")
  let get := fun j => Expr.cast intInfo "LValueToRValue" (.binary locInfo "[]" p (literal j))
  let init := Expr.initList arr [read "n", literal 38]
  let bound := Expr.unary intInfo "++" true (var "n")
  programWith [
    .decl ⟨"n", .int, false⟩ (literal 3),
    .decl ⟨"p", ptr.ty, false⟩ (.cleanup ptr (.newObj ptr (some bound) (some init))),
    .decl ⟨"r", .int, false⟩ (add (add (get 0) (get 1)) (get 2)),
    .eval (.deleteObj {intInfo with ty := .void} true p),
    .ret (some (read "r"))]

set_option maxRecDepth 16384 in
theorem heapPrefix42 : OutcomeOf heapPrefix (.normal 42) :=
  initial_sound (fuel := 144) (by decide +kernel)

/-- A fixed zero extent needs no initializer for the missing first row.
    The result still denotes a live allocation that can be deleted. -/
def emptyRows : Program :=
  let row := Ty.array (.record "E") 2
  let ptr := {intInfo with ty := .ptr row}
  let arr := {intInfo with ty := .array row 0}
  let init := Expr.recordArray arr [] none
  let e := Expr.newObj ptr (some (literal 0)) (some init)
  programWith [
    .eval (.deleteObj {intInfo with ty := .void} true e),
    .ret (some (literal 42))] [{name := "E", fields := []}]

theorem emptyRows42 : OutcomeOf emptyRows (.normal 42) :=
  initial_sound (fuel := 48) (by decide +kernel)

/-- The first element's destructor must still be able to use its
    reference when initialization of the next element fails. -/
def rollbackReference : Program :=
  let log := objInfo "Log"
  let entry := objInfo "Entry"
  let lref := {log with cat := .lvalue}
  let arr := {intInfo with ty := Ty.array entry.ty 2}
  let receiver := fun (i : Info) =>
    let ptr := {intInfo with ty := Ty.ptr i.ty}
    let self := Expr.cast ptr "LValueToRValue" (.var {ptr with cat := .lvalue} "this")
    Expr.unary {i with cat := .lvalue} "*" false self
  let update := fun name (i : Info) obj op n =>
    Func.mk name [⟨"this", .ptr i.ty, false⟩] .void
      (.eval (.binary locInfo op (.member locInfo obj "n") (literal n))) true
  let finish := update "~Entry" entry (.member lref (receiver entry) "log") "=" 40
  let addTwo := update "~Log" log (receiver log) "+=" 2
  let good := Expr.aggregate entry .braces [.extended lref (.aggregate log .braces [var "n"])]
  let bad := Expr.aggregate entry .braces [.call lref "fail" []]
  let fail : Func := ⟨"fail", [], log.ty,
    .eval (.raise {intInfo with ty := .void} (some (literal 7))), false⟩
  let init := Expr.cleanup arr (.recordArray arr [good, bad] none)
  let p := programWith [
    .decl ⟨"n", .int, false⟩ (literal 0),
    .attempt (.block [.arrayDecl ⟨"entries", arr.ty, false⟩ init]) [(none, .block [])],
    .ret (some (read "n"))] [
      { name := "Log", fields := [⟨"n", .int, true⟩], dtor := some "~Log" },
      { name := "Entry", fields := [⟨"log", log.ty, true⟩], dtor := some "~Entry" }]
  {p with funcs := fail :: finish :: addTwo :: p.funcs}

set_option maxRecDepth 32768 in
theorem rollbackReference42 : OutcomeOf rollbackReference (.normal 42) :=
  initial_sound (fuel := 224) (by decide +kernel)

/-- The original registration must survive explicit destruction. Successful
    placement value-initializes the scalar member and discharges the obligation. -/
def rebuildClass (retry : Bool) : Program :=
  let obj := objInfo "X"
  let self := Expr.var {obj with cat := .lvalue} "x"
  let n := Expr.member locInfo self "n"
  let value := Expr.cast intInfo "LValueToRValue" n
  let endObj := Expr.endClass {intInfo with ty := .void} "x" "X"
  let place := Expr.placeClass {intInfo with ty := .ptr obj.ty} "x" "X" (.construct obj "zero" [])
  let destroy : Func := ⟨"~X", [⟨"this", .ptr obj.ty, false⟩], .void, .block [], true⟩
  let p := programWith ([
    .decl ⟨"x", obj.ty, false⟩ (.construct obj "" []),
    .eval (.binary locInfo "=" n (literal 7)), .eval endObj] ++
    (if retry then [.eval place, .ret (some (add value (literal 42)))] else [.ret (some (literal 0))]))
    [{ name := "X", fields := [⟨"n", .int, false⟩], dtor := some "~X" }]
  {p with funcs := destroy :: p.funcs}

set_option maxRecDepth 16384 in
theorem rebuildClass42 : OutcomeOf (rebuildClass true) (.normal 42) :=
  initial_sound (fuel := 128) (by decide +kernel)

set_option maxRecDepth 16384 in
theorem rebuildClassOwed : OutcomeOf (rebuildClass false)
    (.fault (.ub "example: destruction outside its lifetime")) :=
  initial_sound (fuel := 96) (by decide +kernel)

/-- Bind once, then change the condition. The reference used to destroy
    the selected owner disappears before the outer reference rebuilds it.
    A zeroed replacement leaves precisely the other owner's value. -/
def classAlias (left : Bool) : Program :=
  let obj := objInfo "X"
  let lv := {obj with cat := .lvalue}
  let field := fun id => Expr.member locInfo (.var lv id) "n"
  let readN := fun id => Expr.cast intInfo "LValueToRValue" (field id)
  let flag := {intInfo with ty := Ty.bool}
  let flagLoc := Expr.var {flag with cat := .lvalue} "left"
  let choice := Expr.cond lv (.cast flag "LValueToRValue" flagLoc) (.var lv "x") (.var lv "y")
  let destroy : Func := ⟨"~X", [⟨"this", .ptr obj.ty, false⟩], .void, .block [], true⟩
  let p := programWith [
    .decl ⟨"x", obj.ty, false⟩ (.construct obj "" []),
    .decl ⟨"y", obj.ty, false⟩ (.construct obj "" []),
    .eval (.binary locInfo "=" (field "x") (literal 47)),
    .eval (.binary locInfo "=" (field "y") (literal 42)),
    .decl ⟨"left", .bool, false⟩ (.lit flag (if left then 1 else 0)),
    .decl ⟨"chosen", obj.ty, true⟩ choice,
    .eval (.binary {flag with cat := .lvalue} "=" flagLoc (.lit flag (if left then 0 else 1))),
    .block [.decl ⟨"inner", obj.ty, true⟩ (.var lv "chosen"),
      .eval (.endClass {intInfo with ty := .void} "inner" "X")],
    .eval (.placeClass {intInfo with ty := .ptr obj.ty} "chosen" "X" (.construct obj "zero" [])),
    .ret (some (add (readN "x") (readN "y")))]
    [{ name := "X", fields := [⟨"n", .int, false⟩], dtor := some "~X" }]
  {p with funcs := destroy :: p.funcs}

set_option maxRecDepth 32768 in
theorem classAlias_result (left : Bool) :
    OutcomeOf (classAlias left) (.normal (if left then 42 else 47)) := by
  cases left <;> exact initial_sound (fuel := 192) (by decide +kernel)

/-- Counterpart of tests/class_copy_order.cpp. If x is replaced first,
    both copies see 7. In the other order both copies see 42. This
    distinguishes lifetime updates from user-visible initializer reads. -/
def classCopyOrder : Program :=
  let x := objInfo "X"
  let pair := objInfo "Pair"
  let lv := {x with cat := .lvalue}
  let ptr := {intInfo with ty := Ty.ptr x.ty}
  let make := fun dst src => Expr.placeClass ptr dst "X"
    (.construct x "" [.var lv src])
  let ctor : Func := ⟨"Pair.ctor", [⟨"this", .ptr pair.ty, false⟩,
    ⟨"a", ptr.ty, false⟩, ⟨"b", ptr.ty, false⟩], .void, .block [], false⟩
  let p := programWith [
    .decl ⟨"x", x.ty, false⟩ (.aggregate x .braces [literal 42]),
    .decl ⟨"y", x.ty, false⟩ (.aggregate x .braces [literal 7]),
    .decl ⟨"p", pair.ty, false⟩ (.construct pair "Pair.ctor" [make "x" "y", make "y" "x"]),
    .ret (some (.cast intInfo "LValueToRValue" (.member locInfo (.var lv "x") "n")))]
    [{name := "X", fields := [⟨"n", .int, false⟩]}, {name := "Pair", fields := []}]
  {p with funcs := ctor :: p.funcs}

set_option maxRecDepth 32768 in
theorem classCopyOrder_iff (o : Outcome) :
    OutcomeOf classCopyOrder o ↔ o = .normal 7 ∨ o = .normal 42 := by
  have hc : (explore classCopyOrder 512 128 2).complete = true := by decide +kernel
  have hs : (explore classCopyOrder 512 128 2).outcomes = [.normal 7, .normal 42] := by
    decide +kernel
  rw [← explore_iff hc, hs]
  simp

/-- [basic.life]/6–8. A pointer to x.mid.leaf.n survives explicit
    destruction as a storage coordinate. Value-initializing the replacement
    zeros the old 7. A write through the new member is visible through the
    original pointer, which cannot be read before the replacement. -/
def rebuildTree (repair : Bool) : Program :=
  let root := objInfo "Root"
  let mid := objInfo "Mid"
  let leaf := objInfo "Leaf"
  let child := Expr.member {mid with cat := .lvalue} (.var {root with cat := .lvalue} "x") "mid"
  let part := Expr.member {leaf with cat := .lvalue} child "leaf"
  let n := Expr.member locInfo part "n"
  let ptr := {intInfo with ty := Ty.ptr .int}
  let saved := Expr.cast ptr "LValueToRValue" (.var {ptr with cat := .lvalue} "saved")
  let value := Expr.cast intInfo "LValueToRValue" (.unary locInfo "*" false saved)
  let after := if repair then [
      Stmt.eval (.placeClass {ptr with ty := .ptr root.ty} "x" "Root" (.construct root "zero" [])),
      .eval (.binary locInfo "+=" n (literal 42))] else []
  let dtor := fun name (i : Info) =>
    Func.mk name [⟨"this", .ptr i.ty, false⟩] .void (.block []) true
  let p := programWith ([
    .decl ⟨"x", root.ty, false⟩ (.construct root "" []),
    .eval (.binary locInfo "=" n (literal 7)),
    .decl ⟨"saved", ptr.ty, false⟩ (.unary ptr "&" false n),
    .eval (.endClass {intInfo with ty := .void} "x" "Root")] ++ after ++ [.ret (some value)])
    [{name := "Root", fields := [⟨"mid", mid.ty, false⟩], dtor := some "~Root"},
     {name := "Mid", fields := [⟨"leaf", leaf.ty, false⟩], dtor := some "~Mid"},
     {name := "Leaf", fields := [⟨"n", .int, false⟩], dtor := some "~Leaf"}]
  {p with funcs := [dtor "~Root" root, dtor "~Mid" mid, dtor "~Leaf" leaf] ++ p.funcs}

set_option maxRecDepth 32768 in
theorem rebuildTree42 : OutcomeOf (rebuildTree true) (.normal 42) :=
  initial_sound (fuel := 320) (by decide +kernel)

set_option maxRecDepth 32768 in
theorem rebuildTreeGap : OutcomeOf (rebuildTree false)
    (.fault (.ub "example: object outside its lifetime")) :=
  initial_sound (fuel := 192) (by decide +kernel)

/-- A reduction of examples/tree_order.cpp. Initialize the two trees
    directly, copy only the peer's deepest scalar and observe x alone.
    Both copies then see 7 if x is replaced first, or 42 if y is first.
    Braces fix the former order ([dcl.init.list]/4, [expr.call]/8). -/
def treeCopyOrder (braced : Bool) : Program :=
  let root := objInfo "Root"
  let branch := objInfo "Branch"
  let leaf := objInfo "Leaf"
  let pair := objInfo "Pair"
  let ptr := {intInfo with ty := Ty.ptr root.ty}
  let part : Param := ⟨"branch", branch.ty, false⟩
  let value := fun id =>
    let obj := Expr.var {root with cat := .lvalue} id
    let mid := Expr.member {branch with cat := .lvalue} obj "branch"
    let sub := Expr.member {leaf with cat := .lvalue} mid "leaf"
    Expr.cast intInfo "LValueToRValue" (.member locInfo sub "n")
  let init := fun v => Expr.construct root "Root.ctor" [v]
  let make := fun dst src => Expr.placeClass ptr dst "Root" (init (value src))
  let build : Func := ⟨"Root.ctor", [⟨"this", ptr.ty, false⟩, ⟨"v", .int, false⟩], .void,
    .fieldInit part (.aggregate branch .braces [.aggregate leaf .braces [read "v"]]), false⟩
  let ctor : Func := ⟨"Pair.ctor", [⟨"this", .ptr pair.ty, false⟩,
    ⟨"a", ptr.ty, false⟩, ⟨"b", ptr.ty, false⟩], .void, .block [], false⟩
  let name := if braced then "{}Pair.ctor" else "Pair.ctor"
  let p := programWith [
    .decl ⟨"x", root.ty, false⟩ (init (literal 42)),
    .decl ⟨"y", root.ty, false⟩ (init (literal 7)),
    .decl ⟨"p", pair.ty, false⟩ (.construct pair name [make "x" "y", make "y" "x"]),
    .ret (some (value "x"))]
    [{name := "Root", fields := [part]}, {name := "Branch", fields := [⟨"leaf", leaf.ty, false⟩]},
     {name := "Leaf", fields := [⟨"n", .int, false⟩]}, {name := "Pair", fields := []}]
  {p with funcs := build :: ctor :: p.funcs}

set_option maxRecDepth 32768 in
theorem treeCopyOrder_iff (o : Outcome) :
    OutcomeOf (treeCopyOrder false) o ↔ o = .normal 7 ∨ o = .normal 42 := by
  have hc : (explore (treeCopyOrder false) 1024 384 2).complete = true := by decide +kernel
  have hs : (explore (treeCopyOrder false) 1024 384 2).outcomes = [.normal 7, .normal 42] := by
    decide +kernel
  rw [← explore_iff hc, hs]
  simp

set_option maxRecDepth 32768 in
theorem treeCopyBraced_iff (o : Outcome) :
    OutcomeOf (treeCopyOrder true) o ↔ o = .normal 7 := by
  have hc : (explore (treeCopyOrder true) 1024 384 2).complete = true := by decide +kernel
  have hs : (explore (treeCopyOrder true) 1024 384 2).outcomes = [.normal 7] := by decide +kernel
  rw [← explore_iff hc, hs]
  simp

end Theseus.Examples

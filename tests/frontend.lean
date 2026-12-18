import Theseus.Frontend
import Theseus.Run

/-! Integration checks on the elaborated Lean AST, independent of evaluation.
    Run with `lake env lean --run tests/frontend.lean`. -/
open Theseus

private def read (src : String) : IO (Except String Program) :=
  IO.FS.withTempDir fun dir => do
    let path := dir / "input unit.cpp"
    IO.FS.writeFile path src
    loadProgram path.toString

private def expect (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

private def body (p : Program) (name : String := "main") : IO (List Stmt) := do
  let some fn := p.funcs.find? (·.name == name) | throw (IO.userError s!"missing {name}")
  let .block xs := fn.body | throw (IO.userError "missing block")
  return xs

private def literal : IO Unit := do
  let p ← IO.ofExcept (← read "int main(){\r\n  return 42;\r\n}")
  let [.ret (some (.lit i 42))] ← body p | throw (IO.userError "missing literal")
  expect (i.ty == .int && i.cat == .prvalue && i.atLoc.endsWith ":2:10") "literal source info"

private def aliases : IO Unit := do
  let p ← IO.ofExcept (← read "int f(int&); int f(unsigned x) {return x;} int main(){int x=3;return f(x);} int f(int& x){return ++x;}")
  let [.seq [.decl localVar _], .ret (some (.call _ fn [.var i id]))] ← body p
    | throw (IO.userError "direct call with reference argument")
  let some target := p.funcs.find? (·.name == fn) | throw (IO.userError "unresolved function")
  let [param] := target.params | throw (IO.userError "missing parameter")
  expect (param.isRef && id == localVar.id && i.cat == .lvalue) "wrong overload or a copied reference"

private def conversions : IO Unit := do
  let p ← IO.ofExcept (← read "int main(){int x=3; bool b=x; return b;}")
  let [_, .seq [.decl _ (.cast b "IntegralToBoolean" (.cast v "LValueToRValue" (.var x _)))],
      .ret (some (.cast r "IntegralCast" _))] ← body p
    | throw (IO.userError "missing implicit conversions")
  expect (b.ty == .bool && v.ty == .int && x.cat == .lvalue && r.ty == .int) "conversion types"

private def lifetime : IO Unit := do
  let p ← IO.ofExcept (← read "int main(){const int& x=42;return x;}")
  let [.seq [.decl param (.cast _ "ExtendTemporary" (.cast _ "MaterializeTemporaryExpr" _))], _] ← body p
    | throw (IO.userError "missing materialization and extension")
  expect param.isRef "missing reference binding"

private def recordMethods : IO Unit := do
  let p ← IO.ofExcept (← read "struct R { int& n; int y; R(int& i): y(n), n(i) {} ~R(){++n;} int get(){return y;} }; int main(){int x=4;R r{x};R{x};return r.get();}")
  let [⟨"R", [a,b], some dtor⟩] := p.records | throw (IO.userError "missing record")
  let [_, .seq [.decl _ (.construct _ ctor _)], .eval (.cleanup _ (.cast _ "CXXBindTemporaryExpr" _)),
      .ret (some (.call _ meth [.unary _ "&" false (.var _ _)]))] ← body p
    | throw (IO.userError "bad constructor, cleanup or method call")
  expect (ctor.startsWith "{}") "lost braced order"
  let name := (ctor.drop 2).toString
  for member in [name, meth, dtor] do
    let some fn := p.funcs.find? (·.name == member) | throw (IO.userError "missing class function")
    let this :: _ := fn.params | throw (IO.userError "missing receiver")
    expect (this.id == "this" && this.ty == .ptr (.record "R")) "invalid this parameter"
    if member == name then
      let .seq [.fieldInit f _, .fieldInit g (.cast _ "LValueToRValue"
            (.member _ (.unary _ "*" false (.cast _ "LValueToRValue" (.var _ "this"))) ref)), _] := fn.body
        | throw (IO.userError "malformed field initializers")
      expect (a.isRef && f.id == a.id && g.id == b.id && ref == a.id) "field order or identity"

private def probe (src : String) : IO Outcome := do
  let p ← IO.ofExcept (← read src)
  let some out := run p 5000 (initial p) | throw (IO.userError "test ran out of fuel")
  return out

private def trivialTemporary := "struct A{int x; A(A*& p):x(42){p=this;}}; "

private def temporaryBoundaries : IO Unit := do
  for src in [trivialTemporary ++ "int main(){ A* p=nullptr; A{p}; return p->x; }",
              trivialTemporary ++ "int main(){ A* p=nullptr; if (A{p}.x) return p->x; return 0; }",
              trivialTemporary ++ "int main(){ A* p=nullptr; while (A{p}.x) return p->x; return 0; }",
              "const int* save(const int& n){return &n;} int main(){const int* p=save(5);return *p;}"] do
    let out ← probe src
    let .fault (.ub msg) := out | throw (IO.userError s!"escaped temporary: {repr out} in {src}")
    expect (msg.contains "outside its lifetime") msg
  -- The argument temporary lives throughout the call and the outer cast.
  let out ← probe (trivialTemporary ++ "int read(int, A*& p){return p->x;} int main(){A* p=nullptr;return static_cast<int>(read(A{p}.x,p));}")
  let .normal 42 := out | throw (IO.userError s!"premature cleanup: {repr out}")

private def objectCases : List (String × Int) := [
  ("struct A{int& x;int count=++x;A(int& n):x(n){} A(int& n,int v):x(n),count(v){}};" ++
    "int main(){int i=0;A a(i);A b(i,6);return i*10+a.count+b.count;}", 17),
  ("struct A{int x;int y=7;A()=default;};int main(){A z{};return z.x+z.y;}", 7),
  ("struct P{int x=4;int y=x*2;int z;};int main(){P p{3};P q{};return p.y+q.y+p.z+q.z;}", 14),
  ("struct A{int x=4;int y=x+1;};int main(){A* a=new A;A* b=new A{10};" ++
    "int n=a->y+b->y;delete a;delete b;return n;}", 16),
  ("struct G{int& x;G(int& n):x(n){++x;}~G(){x+=2;}};" ++
    "int main(){int n=1;G* p=new G(n);G* q=new G{n};delete p;delete q;return n;}", 7)]

private def objects : IO Unit := do
  for (src, expected) in objectCases do
    let out ← probe src
    let .normal n := out | throw (IO.userError s!"object probe: {repr out} in {src}")
    expect (n == expected) s!"object probe yielded {n}, expected {expected} in {src}"
  let out ← probe "struct A{int x=4;};int main(){A* a=new A;int* p=&a->x;delete a;return *p;}"
  let .fault (.ub msg) := out | throw (IO.userError s!"expired field: {repr out}")
  expect (msg.contains "outside its lifetime") msg

private def failures := [
  ("int main(){\n  double x=0; return 0;}", ":2:10: unsupported type 'double'"),
  ("int main(){int x=x;return x;}", "self-reference"),
  ("int main(){int x=0;return x++ + x;}", "unsequenced"),
  ("int main(){static int x=0;return x;}", "non-automatic"),
  ("int f(); int main(){return f();}", "no definition"),
  ("struct B{}; struct D:B{}; int main(){}", "inheritance"),
  ("struct A{int x;}; int f(A a){return a.x;} int main(){}", "record parameter by value"),
  ("struct A{int x;};int main(){A* p=new A[2];delete[] p;}", "dynamic arrays of records"),
  ("struct A{int x=3;int y;};int main(){A a{.y=5};}", "explicit aggregate element"),
  ("struct alignas(32) A{int x;};int main(){}", "attribute AlignedAttr"),
  ("struct A{alignas(16) int x;};int main(){}", "attribute AlignedAttr"),
  ("struct __attribute__((packed)) A{int x;};int main(){}", "attribute PackedAttr"),
  ("#pragma pack(push,1)\nstruct A{int x;};\n#pragma pack(pop)\nint main(){}",
    ":2:8: unsupported declaration attribute MaxFieldAlignmentAttr"),
  ("struct A{[[no_unique_address]] int x;};int main(){}", "attribute NoUniqueAddressAttr"),
  ("int main(){alignas(16) int x=4;return x;}", "attribute AlignedAttr"),
  ("int main(){return;}", "Clang rejected input")]

def main : IO Unit := do
  literal
  aliases
  conversions
  lifetime
  recordMethods
  temporaryBoundaries
  objects
  for (src, msg) in failures do
    let .error err ← read src | throw (IO.userError s!"unexpected acceptance of {src}")
    expect (err.contains msg && err.contains "input unit.cpp:") s!"expected {msg}, got {err}"
  IO.println s!"frontend: 5 translation checks, 5 lifetime executions, {objectCases.length + 1} object executions, {failures.length} rejection checks passed"

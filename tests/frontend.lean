import Theseus.Frontend
import Theseus.Run
import Theseus.RunTrace

/-! Integration checks on the elaborated Lean AST and selected executions.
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

private def orderConversions : IO Unit := do
  -- Both writes are inside functions. The caller sees two reference
  -- bindings and a separate read of the glvalue returned by g.
  for (source, wrapped, pos) in [
      (include_str "../examples/order_load.cpp", false, ":6:12"),
      (include_str "../examples/order_load_id.cpp", true, ":7:15")] do
    let p ← IO.ofExcept (← read source)
    let [.seq [.decl x _], .ret (some (.binary _ "+" lhs (.call h "_Z1hRi" [.var _ y])))] ← body p
      | throw (IO.userError "missing local or call operands")
    let load ← if wrapped then do
        let .call _ "_Z2idi" [arg] := lhs | throw (IO.userError "missing by-value capture")
        pure arg
      else pure lhs
    let .cast v "LValueToRValue" (.call g "_Z1gRi" [.var _ z]) := load
      | throw (IO.userError "missing caller-side conversion of the reference result")
    expect (x.id == y && x.id == z && g.cat == .lvalue && h.cat == .prvalue &&
      g.ty == .int && v.ty == .int && v.cat == .prvalue && g.atLoc.endsWith pos &&
      v.atLoc == g.atLoc) "wrong reference binding, value category or conversion location"
  -- [expr.call] keeps the two initializations grouped. A read and a write
  -- in arguments of separate unsequenced sibling calls are rejected below.
  let p ← IO.ofExcept (← read ("int pair(int a,int b){return a+b;}" ++
    "int main(){int x=0;return pair(++x,x);}"))
  let [.seq [.decl x _], .ret (some (.call _ _ [
      .cast _ "LValueToRValue" (.unary _ "++" false (.var _ a)),
      .cast _ "LValueToRValue" (.var _ b)]))] ← body p
    | throw (IO.userError "lost the parameter initialization boundaries")
  expect (a == x.id && b == x.id) "wrong argument object"

private def orderFaults : IO Unit := do
  for (source, left, pos) in [
      (include_str "../examples/order_fault_left.cpp", true, ":8:16"),
      (include_str "../examples/order_fault_right.cpp", false, ":8:22")] do
    let p ← IO.ofExcept (← read source)
    let [.attempt (.block [.ret (some (.binary sum "+" a b))])
        [(some caught, .block [.ret (some (.lit _ 42))])]] ← body p
      | throw (IO.userError "missing the sum or its enclosing handler")
    let (div, abrupt) := if left then (a, b) else (b, a)
    let .binary d "/" (.call f "_Z1fv" []) (.call _ "_Z1gv" []) := div
      | throw (IO.userError "division lost its grouping")
    let .call h "_Z1hv" [] := abrupt | throw (IO.userError "misplaced throwing call")
    expect (sum.atLoc.endsWith ":8:16" && d.atLoc.endsWith pos && d.atLoc == f.atLoc &&
      h.atLoc.endsWith (if left then ":8:28" else ":8:16") && caught.ty == .int)
      "wrong fault location, sibling call position or catch type"

private def lifetime : IO Unit := do
  let p ← IO.ofExcept (← read "int main(){const int& x=42;return x;}")
  let [.seq [.decl param (.cleanup _ (.extended _ _))], _] ← body p
    | throw (IO.userError "missing materialization and extension")
  expect param.isRef "missing reference binding"

private def extensionPlans : IO Unit := do
  let p ← IO.ofExcept (← read ("int get(const int& x){return x;} struct R{const int& a; int b;};" ++
    "int main(){R r{1,get(41)};return r.a+r.b;}"))
  let [.seq [.decl owner (.cleanup _ (.aggregate _ .braces
        [.extended a _, .call _ _ [.cast b "MaterializeTemporaryExpr" _]]))], _] ← body p
    | throw (IO.userError "reference member and ordinary call argument need different lifetimes")
  expect (!owner.isRef && a.cat == .lvalue && b.cat == .lvalue && a.ty == b.ty)
    "materialized scalar categories"

private def parenPlans : IO Unit := do
  let p ← IO.ofExcept (← read "struct R{const int& a;};int main(){R x(42);return 0;}")
  let [.seq [.decl _ (.cleanup _ (.aggregate _ .parens
        [.cast _ "MaterializeTemporaryExpr" _]))], _] ← body p
    | throw (IO.userError "parenthesized reference element acquired an extension")
  let p ← IO.ofExcept (← read "int main(){int x[](40,2);int y[4](42);return x[1]+y[3];}")
  let [.seq [.arrayDecl a (.initList _ [_, _])], .seq [.arrayDecl b (.initList _ [_])], _] ← body p
    | throw (IO.userError "missing array prefix or wrong filler")
  expect (a.ty == .array .int 2 && b.ty == .array .int 4) "wrong parenthesized bounds"
  for order in ["S a(1); S b{1};", "S b{1}; S a(1);"] do
    let p ← IO.ofExcept (← read ("struct E{int x=42;int z;};struct S{int k;int j=1;E e;};" ++
      "int main(){" ++ order ++ "return a.e.x+b.e.z;}"))
    let [_, s] := p.records | throw (IO.userError "missing aggregate declarations")
    let some [_, (_, .construct _ name [])] := s.aggregateTails.lookup (.parens, 1)
      | throw (IO.userError "lost the value-initializing default constructor")
    expect (name.startsWith "zero:") "wrong value initialization"
    let some [_, (_, .aggregate _ .braces [])] := s.aggregateTails.lookup (.braces, 1)
      | throw (IO.userError "lost the empty-list initializer")

private def resultPlans : IO Unit := do
  let p ← IO.ofExcept (← read "struct R{const int& a;};int main(){R x=R{42};return x.a;}")
  let [.seq [.decl owner (.cleanup _ (.cast cast "NoOp"
      (.aggregate i .braces [.extended ref _])))], _] ← body p
    | throw (IO.userError "missing reference binding in same-type aggregate result")
  expect (!owner.isRef && owner.ty == i.ty && cast.ty == i.ty && ref.cat == .lvalue)
    "incorrect aggregate result path"

private def selectionPlans : IO Unit := do
  let p ← IO.ofExcept (← read ("int main(){int x=7;const int& r=" ++
    "x?static_cast<const int&>(42):x;return r;}"))
  let [.seq [.decl x _], .seq [.decl r (.cleanup _ (.cond i _ (.cast _ "NoOp" (.extended _ _))
      (.cast _ "NoOp" (.var _ id))))], _] ← body p
    | throw (IO.userError "missing branch-local extension")
  expect (x.id == id && r.isRef && i.cat == .lvalue) "conditional must retain the existing alias"

-- Compare the independently translated declarations with the expected
-- shape, then project the actual fixed execution. Clang's function IDs
-- are resolved from the records rather than equated to the hand AST IDs.
private def rollbackHistories : IO Unit := do
  for (src, count, escape, expected) in [
      (include_str "../tests/rollback_before_first.cpp", 0, false, 0),
      (include_str "../tests/rollback_before_last.cpp", 1, false, 2),
      (include_str "../examples/nested_rollback.cpp", 2, false, 42),
      (include_str "../tests/nested_rollback_escape.cpp", 2, true, 0)] do
    let p ← IO.ofExcept (← read src)
    let [⟨"First", [x], some d1, _, _, _⟩, ⟨"Last", [y], some d2, _, _, _⟩,
         ⟨"Owner", [a,b], some d3, _, _, _⟩] := p.records
      | throw (IO.userError "rollback class, member or destructor missing")
    expect (x.isRef && y.isRef && x.ty == .int && y.ty == .int &&
      !a.isRef && !b.isRef && a.ty == .record "First" && b.ty == .record "Last" &&
      d1 != d2 && d2 != d3 && d1 != d3) "rollback ownership, order or destructor identity"
    let some last := p.funcs.find? (·.name == d2)
      | throw (IO.userError "missing Last destructor")
    expect (!last.nonThrowing) "noexcept(false) lost at rollback boundary"
    let first : RollbackTrace.Ticket := ⟨⟨3,0⟩, 0, d1⟩
    let second : RollbackTrace.Ticket := ⟨⟨4,0⟩, 0, d2⟩
    let wanted : List RollbackTrace.Event := match count, escape with
      | 0, _ => []
      | 1, _ => [.adopted first, .entered first]
      | _, true => [.adopted first, .adopted second, .entered second]
      | _, false => [.adopted first, .adopted second, .entered second, .entered first]
    let some (actual, outcome) := RollbackTrace.record p 137 (initial p)
      | throw (IO.userError "rollback observation ran out of fuel")
    expect (decide (actual = wanted)) s!"rollback word {repr actual}, expected {repr wanted}"
    match outcome with
    | .normal n => expect (!escape && n == expected) "wrong rollback value"
    | .terminated why =>
      expect (escape && why == "exception escaped cleanup during unwinding")
        "wrong termination boundary"
    | .fault f => throw (IO.userError s!"unexpected rollback fault {repr f}")

private def recordMethods : IO Unit := do
  let p ← IO.ofExcept (← read "struct R { int& n; int y; R(int& i): y(n), n(i) {} ~R(){++n;} int get(){return y;} }; int main(){int x=4;R r{x};R{x};return r.get();}")
  let [⟨"R", [a,b], some dtor, _, _, _⟩] := p.records | throw (IO.userError "missing record")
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

private def inheritance : IO Unit := do
  let p ← IO.ofExcept (← read ("struct V {virtual int f(int x) const {return 1;}" ++
    "virtual int f() const {return 3;} virtual ~V(){}};" ++
    "struct L:virtual V{};struct R:virtual V{};" ++
    "struct D:L,R{int n;int f(int x) const {return x;}};" ++
    "int call(V& b){return b.f(2)+b.V::f(5);}" ++
    "int get(D& d){V& v=d;L* a=&d;return v.f();} int main(){return 0;}"))
  let [v,l,r,d] := p.records | throw (IO.userError "expected four class definitions")
  expect (d.fields.length == 4 &&
    (d.fields.take 3).map (·.id) == ["virtual:V", "base:L", "base:R"]) "diamond base order"
  expect (d.virtualDtor && l.virtuals.isEmpty && r.virtuals.isEmpty &&
    d.virtuals.map (·.1) == ["f(int) const"] && v.virtuals.length == 2) "inherited virtuals"
  let some name := v.virtuals.lookup "f(int) const" | throw (IO.userError "missing overload")
  let [.ret (some (.binary _ "+" (.call _ dynamic _) (.call _ direct _)))] ← body p "_Z4callR1V"
    | throw (IO.userError "expected dynamic and explicitly qualified calls")
  expect (direct == name && dynamic == "virtual:" ++ name) "wrong dispatch or overload"
  let [.seq [.decl _ (.baseCast a [("V",true)] _)],
      .seq [.decl _ (.baseCast b [("L",false)] _)], _] ← body p "_Z3getR1D"
    | throw (IO.userError "missing virtual or nonvirtual upcast")
  expect (a.cat == .lvalue && b.ty == .ptr (.record "L")) "wrong base conversion category or type"

private def arrayFields : IO Unit := do
  let p ← IO.ofExcept (← read ("struct E{int n;E():n(0){}E(int x):n(x){}};" ++
    "struct O{int a[2];int b[2];E v[3];O():b{},v{{4}}{}};int main(){O x;return x.b[0]+x.v[0].n;}"))
  let [_, owner] := p.records | throw (IO.userError "array owner missing")
  let [a,b,v] := owner.fields | throw (IO.userError "missing member array declarations")
  let some ctor := p.funcs.find? (·.name == "_ZN1OC1Ev") | throw (IO.userError "constructor missing")
  let .seq [.fieldDefault _ vacant, .fieldInit zero (.initList _ []), .fieldInit elems (.cleanup _
      (.recordArray _ [.construct _ named [.lit _ 4]] (some (.construct _ fill [])))), _] := ctor.body
    | throw (IO.userError "expected default-initialized a, zero initialized b and partly filled v")
  expect (a.ty == .array .int 2 && a.id == vacant.id && b.id == zero.id && v.id == elems.id &&
    v.ty == .array (.record "E") 3 && named != fill) "array types or selected element constructors"

private def copyOnly := "struct E{int n;E():n(1){}E(const E& e):n(e.n+1){}};" ++
  "struct A{E a[36];};int main(){A x{};x.a[35].n=7;A y=static_cast<A&&>(x);" ++
  "return y.a[0].n+y.a[35].n+x.a[35].n;}"

private def matrixSource := "struct E{int n;E():n(3){}E(int x):n(x){}};" ++
  "struct M{int a[2][3];E e[3][2];M():a{{1}}{}};" ++
  "int main(){M m;M n=m;int (*p)[3]=m.a;return p[0][0]+n.e[1][1].n;}"

private def matrixRefs := "struct M{int a[2][3];};int (&first(M& m))[3]{return m.a[0];}" ++
  "int& at(int (&r)[3]){return r[2];}int read(const int (&a)[2][3]){return a[1][2];}" ++
  "int main(){M m{};int(&row)[3]=m.a[1];auto &b=m.a;const int(&c)[3]=m.a[1];" ++
  "int(*p)[3]=&row;int(*&ref)[3]=p;at(row)=40;first(m)[0]=2;return read(b)+c[0]+ref[-1][0];}"

private def standaloneSource := "struct E{int n;E():n(7){}};int main(){int n=3;int a[2][3];" ++
  "auto p=new int[n][3];auto q=new int[n][3]();auto r=new int[n][3]{{2}};auto s=new E[n][3];" ++
  "a[1][2]=13;p[2][1]=20;int v=a[1][2]+p[2][1]+q[2][0]+r[0][0]+r[2][1]+s[1][0].n;" ++
  "delete[] s;delete[] r;delete[] q;delete[] p;return v;}"

private def localSource := "struct E{int n;E(int x):n(x){}};int main(){int x;int* p;int a[3];" ++
  "int b[3]{40,b[0]+1,b[1]+1};E c[2]{40,c[0].n+2};int d[2][2]{{20},{d[0][0]+22}};" ++
  "p=&x;*p=b[2];a[2]=c[1].n;return x==42&&a[2]==42?d[1][0]:1;}"

private def selfAddress := "int f(int* p,int*& q){q=p;return 42;}" ++
  "int main(){int* q=nullptr;int x=f(&x,q);return q==&x?*q:1;}"

private def selfRecord := "struct E{int n;E(E* x):n(x==this?42:1){}};int main(){E e(&e);return e.n;}"

private def selfAggregate := "struct E{int n;int m;int k=m+1;};int main(){E e{40,e.n+1};return e.k;}"

private def dmiTemporary := "struct T{int& n;~T(){n=42;}};struct E{int& n;int x=T{n}.n;int y=n;};"

private def dmiAggregate := dmiTemporary ++ "int main(){int n=0;E e{n};return n-e.y;}"

private def dmiPlans : IO Unit := do
  let p ← IO.ofExcept (← read dmiAggregate)
  let [_, r] := p.records | throw (IO.userError "D28 missing record")
  let some [(_, x), (_, _)] := r.aggregateTails.lookup (.braces, 1)
    | throw (IO.userError "D28 missing aggregate defaults in the caller")
  if let .cleanup .. := x then throw (IO.userError "D28 shortened the initializer temporary lifetime")
  let [_, .seq [.decl _ (.cleanup _ (.aggregate _ .braces _))], _] ← body p
    | throw (IO.userError "D28 missing enclosing cleanup")

private def destinationPlans : IO Unit := do
  let p ← IO.ofExcept (← read selfAddress)
  let [_, .seq [.decl x (.call _ _ [.unary _ "&" false (.var i id), _])], _] ← body p
    | throw (IO.userError "lost address in the local's own initializer")
  expect (x.id == id && i.ty == .int && i.cat == .lvalue) "incorrect scalar destination"
  let p ← IO.ofExcept (← read selfRecord)
  let [.seq [.decl x (.construct _ _ [.unary _ "&" false (.var _ id)])], _] ← body p
    | throw (IO.userError "lost the destination passed to the constructor")
  expect (x.id == id && x.ty == .record "E") "incorrect constructor destination"
  let p ← IO.ofExcept (← read selfAggregate)
  let [.seq [.decl _ (.aggregate _ .braces [_, _])], _] ← body p
    | throw (IO.userError "aggregate fields must initialize in the destination")
  let [r] := p.records | throw (IO.userError "missing aggregate record")
  let some [(f, _)] := r.aggregateTails.lookup (.braces, 2) | throw (IO.userError "missing default tail")
  expect (r.fields.getLast?.map (·.id) == some f.id) "incorrect defaulted field"
  let p ← IO.ofExcept (← read "int main(){int a[2]{1};int b[2][3]{{2}};return a[0]+b[0][0];}")
  let [.seq [.arrayDecl _ (.initList ..)], .seq [.arrayDecl _ (.recordArray ..)], _] ← body p
    | throw (IO.userError "ordinary array initializers must use destination storage")

private def localPlans : IO Unit := do
  let p ← IO.ofExcept (← read localSource)
  let .seq [.uninit xi x] :: .seq [.uninit pi ptr] :: .seq [.uninit ai a] ::
      .seq [.arrayDecl b (.initList bi [_, _, _])] ::
      .seq [.arrayDecl c (.cleanup _ (.recordArray ci [_, _] none))] ::
      .seq [.arrayDecl d (.recordArray di [_, _] none)] :: _ ← body p
    | throw (IO.userError "missing uninitialized local or early array binding")
  expect (x.ty == .int && xi.ty == x.ty && ptr.ty == .ptr .int && pi.ty == ptr.ty &&
    a.ty == .array .int 3 && ai.ty == a.ty && b.ty == a.ty && bi.ty == b.ty &&
    c.ty == .array (.record "E") 2 && ci.ty == c.ty &&
    d.ty == .array (.array .int 2) 2 && di.ty == d.ty) "local declaration lost its type"
  let p ← IO.ofExcept (← read "struct E{int n;};int main(){int a[3]{E{40}.n,a[0]+2};return a[1];}")
  let [.seq [.arrayDecl _ (.cleanup _ (.initList _ [_, _]))], _] ← body p
    | throw (IO.userError "lost full-expression cleanup around a trivial temporary")
  let p ← IO.ofExcept (← read "int main(){int a[]{42,a[0]};return a[1];}")
  let [.seq [.arrayDecl arr (.initList _ [_, .cast _ "LValueToRValue"
      (.binary _ "[]" (.cast _ "ArrayToPointerDecay" (.var src id)) _)])], _] ← body p
    | throw (IO.userError "missing reference to the current array")
  expect (arr.id == id && arr.ty == .array .int 2 && src.ty == arr.ty && src.cat == .lvalue)
    "incorrect completed type or declaration for an inferred bound"

private def newArrayPlans : IO Unit := do
  let p ← IO.ofExcept (← read ("int main(){int n=3;auto a=new int[n](1,2);" ++
    "auto b=new int[static_cast<unsigned long>(n)];auto c=new int[n+1u];" ++
    "delete[] a;delete[] b;delete[] c;}"))
  let _ :: .seq [.decl _ (.newObj _ (some (.cast si "LValueToRValue" _))
        (some (.initList ai [.lit _ 1, .lit _ 2])))] ::
      .seq [.decl _ (.newObj _ (some (.cast ui "NoOp" (.cast _ "IntegralCast" _))) none)] ::
      .seq [.decl _ (.newObj _ (some (.binary sum "+" (.cast _ "IntegralCast" _) _)) none)] ::
      _ ← body p | throw (IO.userError "incorrect conversion of a runtime array bound")
  expect (si.ty == .int && ui.ty == .ulong && sum.ty == .uint && ai.ty == .array .int 2)
    "lost signedness, explicit cast, usual arithmetic conversion or initializer prefix"

private def standalonePlans : IO Unit := do
  let p ← IO.ofExcept (← read standaloneSource)
  let _ :: .seq [.arrayDecl a (.recordArray ai [] none)] ::
      .seq [.decl _ (.newObj ptr (some _) none)] ::
      .seq [.decl _ (.newObj _ (some _) (some (.recordArray blank [] (some (.initList _ [])))))] ::
      .seq [.decl _ (.newObj _ (some _) (some (.recordArray partialRows
        [.initList _ [.lit _ 2]] (some (.initList _ [])))))] ::
      .seq [.decl _ (.cleanup _ (.newObj _ (some _) (some (.recordArray _ []
        (some (.recordArray row [] (some (.construct leaf _ []))))))))] :: _ ← body p
    | throw (IO.userError "missing local or heap matrix initializer")
  let ints := Ty.array .int 3
  expect (a.ty == .array ints 2 && ai.ty == a.ty && ptr.ty == .ptr ints &&
    blank.ty == .array ints 0 && partialRows.ty == .array ints 1 &&
    leaf.ty == .record "E" && row.ty == .array leaf.ty 3) "lost static row type or dynamic array bound"

private def matrixPlans : IO Unit := do
  let p ← IO.ofExcept (← read matrixSource)
  let some ctor := p.funcs.find? (·.name == "_ZN1MC1Ev") | throw (IO.userError "missing matrix constructor")
  let .seq [
      .fieldInit a (.recordArray _ [.initList _ [.lit _ 1]] (some (.initList _ []))),
      .fieldInit b (.cleanup _ (.recordArray _ [] (some
        (.recordArray _ [] (some (.construct i _ [])))))), _] := ctor.body
    | throw (IO.userError "missing scalar row or repeated class initializer")
  expect (a.ty == .array (.array .int 3) 2 && b.ty == .array (.array (.record "E") 2) 3 &&
    i.ty == .record "E") "matrix extents or class leaf type"
  let some copy := p.funcs.find? (·.name == "_ZN1MC1ERKS_") | throw (IO.userError "missing matrix copy")
  let .seq [.arrayCopy s _ _ none, .arrayCopy e _ _ (some _), _] := copy.body
    | throw (IO.userError "expected one copy operation for each matrix field")
  expect (s.ty == .int && e.ty == .record "E") "wrong leaf type in a nested array copy"
  let [_, _, .seq [.decl param (.cast ptr "ArrayToPointerDecay" (.member arr _ _))], _] ← body p
    | throw (IO.userError "missing row pointer decay")
  expect (param.ty == .ptr (.array .int 3) && ptr.ty == param.ty && arr.ty == a.ty)
    "array decay lost a row extent"
  let p ← IO.ofExcept (← read matrixRefs)
  let some first := p.funcs.find? (·.name == "_Z5firstR1M") | throw (IO.userError "missing row accessor")
  let some readAll := p.funcs.find? (·.name == "_Z4readRA2_A3_Ki") | throw (IO.userError "missing reader")
  let [whole] := readAll.params | throw (IO.userError "missing reference parameter")
  let _ :: .seq [.decl row _] :: .seq [.decl deduced _] :: _ ← body p
    | throw (IO.userError "missing explicit or deduced array reference")
  expect (whole.isRef && row.isRef && deduced.isRef && row.ty == .array .int 3 &&
    first.result == row.ty && whole.ty == a.ty && deduced.ty == whole.ty) "array reference lost its bounds"

private def memberArrayCopy : IO Unit := do
  let p ← IO.ofExcept (← read "struct A{int a[100000];};int main(){A x{};A y=x;return y.a[99999];}")
  let some ctor := p.funcs.find? (·.name == "_ZN1AC1ERKS_") | throw (IO.userError "missing array copy")
  let .seq [.arrayCopy i f (.member src _ id) none, .block []] := ctor.body
    | throw (IO.userError "expected one scalar copy loop for a large array")
  expect (i.ty == .int && f.ty == .array .int 100000 && f.id == id &&
    src.cat == .lvalue && src.ty == f.ty) "wrong scalar array copy source"
  expect (run p 150 (initial p)).isNone "large array copy did not consume per-element fuel"
  let p ← IO.ofExcept (← read copyOnly)
  let some ctor := p.funcs.find? (·.name == "_ZN1AC1EOS_") | throw (IO.userError "missing array move")
  let .seq [.arrayCopy i f (.member src _ id) (some selected), .block []] := ctor.body
    | throw (IO.userError "expected a record array copy loop")
  expect (i.ty == .record "E" && f.id == id && src.cat == .xvalue &&
    selected == "_ZN1EC1ERKS_") "move of owner did not select the element copy constructor"

private def trivialValue :=
  "struct R{int n;};struct O{R a[2];O()=default;};int main(){O x{};return x.a[0].n+x.a[1].n+42;}"

private def nestedValue := "struct R{int n;R(){n+=3;}};struct I{R a[2];};struct O{I x;int m;};" ++
  "int main(){O o=O();return o.x.a[0].n+o.x.a[1].n+o.m;}"

private def flatValue :=
  "struct T{int n;int a[3];int k=n+a[2]+5;};int main(){T x=T();return x.n+x.k;}"

private def zeroPlans : IO Unit := do
  for (src, expected) in [(trivialValue, "zero"), (nestedValue, "zero:_ZN1OC1Ev"), (flatValue, "zero:default.T")] do
    let p ← IO.ofExcept (← read src)
    let [.seq [.decl _ (.construct _ ctor [])], _] ← body p
      | throw (IO.userError s!"expected a zero-initialization plan in {src}")
    expect (ctor == expected) s!"expected {expected}, got {ctor}"
    if ctor.startsWith "zero:" then
      expect (p.funcs.any (·.name == (ctor.drop 5).toString)) "missing generated default constructor"
    if src == flatValue then
      let some fn := p.funcs.find? (·.name == "default.T") | throw (IO.userError "no default constructor")
      let .seq [.fieldDefault _ n, .fieldDefault _ a, .fieldInit k _] := fn.body
        | throw (IO.userError "expected a single declaration-order pass after preliminary zeroing")
      expect (n.ty == .int && a.ty == .array .int 3 && k.ty == .int) "wrong default field order"

private def templatePhase := "template<class T,int K> constexpr int f(T n){" ++
  "if(__builtin_is_constant_evaluated())return n+K;return n-K;}" ++
  "int main(){constexpr int i=f<int,3>(8);const int j=f<int,3>(8);int k=f<int,3>(8);return i+j+k;}"

private def specialization : IO Unit := do
  let p ← IO.ofExcept (← read templatePhase)
  let [.seq [.constDecl _ (.specialization _ c _)],
       .seq [.constDecl _ (.specialization _ folded _)],
       .seq [.decl _ (.specialization _ runtime _)], _] ← body p
    | throw (IO.userError "missing specialization or constant declaration")
  expect (c == folded && c == runtime && p.constantFns == [c]) "inconsistent specialization or phase"
  let [.branch (.isConstant i) _ _, _] ← body p c
    | throw (IO.userError "missing evaluation context test")
  expect (i.ty == .bool) "phase test type"

private def floatBits := "int main(){float x=0x1.8p+0f;unsigned int b=__builtin_bit_cast(unsigned int,x);" ++
  "return b==0x3fc00000u;}"

private def floating : IO Unit := do
  let p ← IO.ofExcept (← read floatBits)
  let [.seq [.decl _ (.fpLit f "1.5")],
       .seq [.decl _ (.cast b "BitCast" (.cast l "LValueToRValue" _))], _] ← body p
    | throw (IO.userError "missing floating literal or bitwise cast")
  expect (f.ty == .float32 && b.ty == .uint && l.ty == .float32) "wrong floating types"

private def probe (src : String) : IO Outcome := do
  let p ← IO.ofExcept (← read src)
  let some out := run p 5000 (initial p) | throw (IO.userError "test ran out of fuel")
  return out

private def arrayHeader := "#include <array>\n"

private def placed (body : String) := "#include <new>\nint main(){" ++ body ++ "}"

private def placementPlans : IO Unit := do
  let p ← IO.ofExcept (← read (placed "using I=int;int x=1;x.~I();::new (&x) int{42};return x;"))
  let [_, .seq [.decl x _], .eval (.endInt d a), .eval (.place n b (some (.lit v 42))), .ret _] ← body p
    | throw (IO.userError "expected scalar destruction and placement construction")
  expect (x.id == a && a == b && d.ty == .void && n.ty == .ptr .int &&
    v.ty == .int && v.cat == .prvalue && d.cat == .prvalue && n.cat == .prvalue && n.atLoc.contains ":2:")
    "placement destination, location or result type"
  let p ← IO.ofExcept (← read (placed ("int x=3;::new (&x) int(42u);::new (&x) int{42u};" ++
    "::new (&x) int{};::new (&x) int();::new (&x) int(x);")))
  let [.seq [.decl x _], .eval (.place _ a (some (.cast i "IntegralCast" (.lit u 42)))),
       .eval (.place _ b (some (.cast j "IntegralCast" (.lit w 42)))),
       .eval (.place _ c (some (.lit _ 0))), .eval (.place _ d (some (.lit _ 0))),
       .eval (.place _ e (some (.cast k "LValueToRValue" (.var _ f))))] ← body p
    | throw (IO.userError "missing placement conversion, zero initialization or load")
  expect ([a,b,c,d,e,f].all (· == x.id) && u.ty == .uint && w.ty == .uint &&
    [i,j,k].all fun info => info.ty == .int && info.cat == .prvalue)
    "placement conversion or target mismatch"
  let p ← IO.ofExcept (← read (placed "int x=3;int n=0;::new (&x) int{true?(++n,41):throw 2};"))
  let [.seq [.decl x _], .seq [.decl n _], .eval (.place _ dst (some (.cond i _
        (.binary _ "," (.unary _ "++" false (.var _ side)) (.lit _ 41))
        (.raise _ (some (.lit _ 2))))))] ← body p
    | throw (IO.userError "placement must retain the conditional, comma and throwing arm")
  expect (dst == x.id && side == n.id && i.ty == .int && i.cat == .prvalue)
    "placement initializer lost its operand or result type"
  let p ← IO.ofExcept (← read (placed "int x=3;::new (&x) int;"))
  let [.seq [.decl x _], .eval (.place i id none)] ← body p
    | throw (IO.userError "bare placement must not synthesize a zero initializer")
  expect (id == x.id && i.ty == .ptr .int && i.cat == .prvalue)
    "bare placement destination or pointer result"
  for src in [placed "int x=*::new (&x) int(42);return x;",
              placed "int x=(::new (&x) int,42);return x;",
              "int main(){using I=int;int x=3;x.~I();x.~I();}"] do
    let .fault (.unsupported msg) ← probe src
      | throw (IO.userError s!"expected an inactive destination in {src}")
    expect (msg.contains "invalid scalar lifetime transition" && msg.contains "input unit.cpp:")
      "expected a located scalar lifetime exclusion"

private def referencePlacementPlan : IO Unit := do
  let p ← IO.ofExcept (← read (placed ("using I=int;int x=1,y=2;int& a=(x),&b=a;" ++
    "int& r=(++x?b:(y));(r).~I();::new (&(r)) int{42};return x;")))
  let [_, .seq [.decl x _, .decl y _], .seq [.decl a (.var _ u), .decl b (.var _ v)],
       .seq [.decl r (.cond c _ (.var _ left) (.var _ right))],
       .eval (.endInt _ d), .eval (.place _ dst (some (.lit _ 42))), .ret _] ← body p
    | throw (IO.userError "missing reference chain or conditional placement target")
  expect (a.isRef && b.isRef && r.isRef && u == x.id && v == a.id &&
    c.cat == .lvalue && left == b.id && right == y.id && d == r.id && dst == r.id)
    "placement and destruction must retain the selected reference declaration"

private def classInput (decls code : String) :=
  "#include <new>\n" ++ decls ++ "\nint main(){" ++ code ++ "}"

private def classEntry :=
  "struct X{int* p;int n;X(int* q,int a):p(q),n(a){}~X(){*p+=n;}};"

private def classValue := "struct X{int n;explicit X(int a):n(a){}};"

private def classPlacementPlans : IO Unit := do
  let p ← IO.ofExcept (← read (classInput classEntry
    "int c=0;X x(&c,1);x.~X();::new (&x) X(&c,41u);::new (&x) X{&c,2};"))
  let [r] := p.records | throw (IO.userError "expected one class from <new> input")
  let [.seq [.decl c _], .seq [.decl x (.construct _ ctor _)], .eval (.endClass d a "X"),
       .eval (.cleanup _ (.placeClass n b "X" (.construct ci fn [
         .unary _ "&" false (.var _ q), .cast v "IntegralCast" (.lit u 41)]))),
       .eval (.cleanup _ (.placeClass _ z "X" (.construct _ listCtor _)))] ← body p
    | throw (IO.userError "missing destructor call, placement destination or constructor operands")
  expect (r.name == "X" && r.dtor.isSome && x.id == a && a == b && b == z && c.id == q &&
    d.ty == .void && d.cat == .prvalue && n.ty == .ptr (.record "X") && n.cat == .prvalue &&
    n.atLoc.endsWith ":3:37" && ci.ty == x.ty && ci.cat == .prvalue && v.ty == .int &&
    u.ty == .uint && fn == ctor && listCtor == "{}" ++ ctor && p.funcs.any (·.name == ctor))
    "wrong class identity, overload, conversion, source location or braced order"
  let p ← IO.ofExcept (← read (classInput
    "struct A{}; struct X{int n=7;X()=default;~X()=default;};"
    "X x; x.~X(); ::new (&x) X; ::new (&x) X(); ::new (&x) X{};"))
  let [_, r] := p.records | throw (IO.userError "expected two user class definitions")
  let [_, .eval (.endClass ..),
       .eval (.cleanup _ (.placeClass _ _ "X" (.construct _ "default.X" []))),
       .eval (.cleanup _ (.placeClass _ _ "X" (.construct _ "zero:default.X" []))),
       .eval (.cleanup _ (.placeClass _ _ "X" (.construct _ "zero:default.X" [])))] ← body p
    | throw (IO.userError "missing default placement or preliminary zero-initialization")
  expect (r.dtor.isNone && r.name == "X") "trivial defaulted destructor acquired an obligation"

private def classReferenceSource := classInput classValue
  ("int n=0;X x(1),y(2);X& a=(x),&b=a;X& r=(++n?b:(y));" ++
   "(r).~X();::new (&(r)) X{39};return x.n+y.n+n;")

private def classReferencePlan : IO Unit := do
  let p ← IO.ofExcept (← read classReferenceSource)
  let [_, .seq [.decl x _, .decl y _], .seq [.decl a (.var _ u), .decl b (.var _ v)],
       .seq [.decl r (.cond c _ (.var _ left) (.var _ right))], .eval (.endClass _ d "X"),
       .eval (.cleanup _ (.placeClass _ dst "X" (.construct _ _ [.lit _ 39]))), .ret _] ← body p
    | throw (IO.userError "missing class reference chain or conditional placement target")
  expect (a.isRef && b.isRef && r.isRef && u == x.id && v == a.id &&
    c.ty == .record "X" && c.cat == .lvalue && left == b.id && right == y.id &&
    d == r.id && dst == r.id) "class lifetime operations must retain the selected reference ID"
  let .fault (.unsupported msg) ← probe (classInput classValue
    "X x(1);X& a=x,&b=a;::new (&a) X((::new (&b) X(42),1));")
    | throw (IO.userError "nested aliases reused the same pending class storage")
  expect (msg.contains "invalid class lifetime transition" && msg.contains "input unit.cpp:")
    "expected a located pending class replacement exclusion"

private def nestedEntry :=
  "struct D{int* p;int n;D(int* q,int i):p(q),n(i){}~D(){*p+=n;}};" ++
  "struct X{D d;X(int* p,int i):d(p,i){}};"

private def nestedValueClass :=
  "struct D{int n;D(int i):n(i){}};struct M{D d;M(int i):d(i){}};" ++
  "struct X{M m;X(int i):m(i){}};"

private def nestedTrivial := "struct D{int n;};struct X{D d;X()=default;};"

private def nestedThrowDtor :=
  "struct D{int n;D(int i):n(i){}~D() noexcept(false){if(n)throw n;}};"

private def nestedThrowBody :=
  "X x(42);try{x.~X();}catch(int i){::new (&x) X(0);return i;}return 0;"

private def nestedClassPlans : IO Unit := do
  let p ← IO.ofExcept (← read (classInput nestedEntry
    "int n=0;X x(&n,2);X& r=x;r.~X();::new (&r) X(&n,40);"))
  let [leaf, outer] := p.records | throw (IO.userError "expected two nested replacement records")
  let [d] := outer.fields | throw (IO.userError "missing owned field")
  let some dt := outer.dtor | throw (IO.userError "implicit member teardown was marked trivial")
  let some fn := p.funcs.find? (·.name == dt) | throw (IO.userError "missing generated destructor")
  let [_, .seq [.decl x (.construct _ ctor _)], .seq [.decl r (.var _ src)],
       .eval (.endClass _ a "X"), .eval (.cleanup _ (.placeClass _ b "X" (.construct _ c _)))] ← body p
    | throw (IO.userError "lost nested placement constructor or destructor")
  expect (leaf.dtor.isSome && fn.nonThrowing && d.ty == .record leaf.name && !d.isRef &&
    src == x.id && a == r.id && b == r.id && c == ctor)
    "wrong member ownership, destructor specification or nested placement destination"

/-- Clang can omit the empty body of a defaulted destructor. Remove just
    that body from a selected declaration, retaining its resolved type. -/
private def bodylessDestructor : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "input unit.cpp"
  IO.FS.writeFile path (nestedThrowDtor ++ "struct X{D d;};int main(){X x{D(0)};}")
  let (s, ast) ← IO.ofExcept (← Frontend.readUnit path.toString)
  let decls := (Frontend.children ast).map fun j =>
    if Frontend.kind j != "CXXRecordDecl" || Frontend.str j "name" != "X" then j
    else j.setObjVal! "inner" (.arr ((Frontend.children j).map fun m =>
      if Frontend.kind m == "CXXDestructorDecl" then m.setObjVal! "inner" (.arr #[]) else m).toArray)
  let p ← IO.ofExcept (Frontend.translate s (ast.setObjVal! "inner" (.arr decls.toArray)))
  let [_, outer] := p.records | throw (IO.userError "expected two destructor records")
  let some dt := outer.dtor | throw (IO.userError "missing nontrivial destructor without a body")
  let some fn := p.funcs.find? (·.name == dt) | throw (IO.userError "missing destructor receiver")
  expect (!fn.nonThrowing && fn.params.length == 1) "lost implicit throwing destructor specification"

private def deletedDefault :=
  "struct D{int n;D(int i):n(i){}};struct X{D d;X()=default;X(int i):d(i){}};"

private def deletedCopy :=
  "struct D{int n;D(int i):n(i){}D(const D&)=delete;~D(){}};" ++
  "struct X{D d;X(int i):d(i){}X(const X&)=default;};"

private def deletedDestructor := "struct D{~D()=delete;};struct X{D d;~X()=default;};"

private def deletedReferenceDefault :=
  "struct Y{int& r;int n=40;Y()=default;Y(int& i):r(i){}};" ++
  "int main(){int i=2;Y y(i);return y.n+y.r;}"

private def deletedSpecialPlans : IO Unit := do
  let p ← IO.ofExcept (← read (deletedDestructor ++ deletedReferenceDefault))
  let [d, x, _] := p.records | throw (IO.userError "missing classes with deleted special members")
  expect (d.dtor.isNone && x.dtor.isNone && !p.funcs.any (·.name == "default.Y"))
    "a deleted special member acquired a callable definition"

private def publication := "#include <atomic>\n#include <thread>\n" ++
  "int main(){int data=0;int result=0;std::atomic<int> flag{0};" ++
  "std::thread writer([&]{data=42;flag.store(1,std::memory_order_release);});" ++
  "std::thread reader([&]{if(flag.load(std::memory_order_acquire)){result=data;}});" ++
  "writer.join();reader.join();return result+data;}"

private def standardHeaders : IO Unit := do
  let src := arrayHeader ++ "int main(){std::array<int,4> a{{2,4,6}};int& r=a[0];++r;" ++
    "if(&r!=&a[0])return 255; for(auto& x:a)++x;int n=0;" ++
    "for(const int& x:a)n+=x;for(int y:a)++y;return n+a[0];}"
  let .normal 21 ← probe src | throw (IO.userError "array binding or range traversal")
  let .fault (.ub bounds) ← probe (arrayHeader ++ "int main(){std::array<int,2>a{};a[2];return 0;}")
    | throw (IO.userError "discarded invalid array glvalue")
  expect (bounds.contains "index out of bounds") "wrong array diagnostic"
  let p ← IO.ofExcept (← read publication)
  let [.seq [.decl d _], .seq [.decl r _], .publish _ data result 42 true true, .ret _] ← body p
    | throw (IO.userError "missing checked publication")
  expect (d.id == data && r.id == result && data != result) "shared declaration identity"
  let some (.normal 84) := run p 5000 (initial p) | throw (IO.userError "publication execution")
  let .fault (.ub race) ← probe (publication.replace "memory_order_release" "memory_order_relaxed")
    | throw (IO.userError "relaxed publication diagnosis")
  expect (race.contains "data race") "wrong race diagnostic"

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
  ("struct P{int x;bool b;};int main(){double v=41.75;P p(v,2);return p.x+p.b;}", 42),
  ("struct E{int x;};struct S:E{int y;};int main(){S s(E{40},2);return s.x+s.y;}", 42),
  ("struct P{int x;int y;};int main(){P p(40,p.x+2);return p.y;}", 42),
  ("struct S{int x;int y;};int main(){try{throw S(40,2);}catch(const S& s){return s.x+s.y;}}", 42),
  ("struct E{int a[3];E(int x):a(x,2){}};int main(){E e(40);return e.a[0]+e.a[1]+e.a[2];}", 42),
  ("int main(){int x[2][2]({40,1},{1});return x[0][0]+x[0][1]+x[1][0]+x[1][1];}", 42),
  ("struct E{int x;E(int n):x(n){} E():x(1){}};int main(){E a[2](41);return a[0].x+a[1].x;}", 42),
  ("struct R{const int& n;};int f(const R& r){return r.n;}int main(){return f(R(42));}", 42),
  ("struct R{const int& n;};struct W{R r;};int main(){int x=42;W w(R{x});return w.r.n;}", 42),
  ("struct R{int& n;};int main(){int n=40;R r(n);r.n+=2;return n;}", 42),
  ("struct E{int n;};int main(){int n=40;E a[](E(n++),E(n++));return a[1].n+1;}", 42),
  ("struct R{int a;int b=a+2;};int main(){R* r=new R(40);int k=r->b;delete r;return k;}", 42),
  ("struct A{int& x;int count=++x;A(int& n):x(n){} A(int& n,int v):x(n),count(v){}};" ++
    "int main(){int i=0;A a(i);A b(i,6);return i*10+a.count+b.count;}", 17),
  ("struct A{int x;int y=7;A()=default;};int main(){A z{};return z.x+z.y;}", 7),
  ("struct P{int x=4;int y=x*2;int z;};int main(){P p{3};P q{};return p.y+q.y+p.z+q.z;}", 14),
  ("struct A{int x=4;int y=x+1;};int main(){A* a=new A;A* b=new A{10};" ++
    "int n=a->y+b->y;delete a;delete b;return n;}", 16),
  ("struct G{int& x;G(int& n):x(n){++x;}~G(){x+=2;}};" ++
    "int main(){int n=1;G* p=new G(n);G* q=new G{n};delete p;delete q;return n;}", 7)]

-- Class-valued members, repeated array fillers and integer unwinding.
private def resultHolder := "struct D{int* p;~D(){*p=0;}};struct R{const D& d;};"

private def extendedCases : List (String × Int) := [
  ("int main(){int n=7;const int& x=false?static_cast<const int&>(42):n;n=42;return x;}", 42),
  ("int main(){int n=7;const int& x=true?static_cast<const int&>(42):n;n=1;return x;}", 42),
  ("struct B{int* p;~B(){*p=10**p+2;}};struct V:virtual B{V(int* p):B{p}{}~V(){*p=10**p+4;}};" ++
    "int main(){int n=0;{const B& x=V{&n};if(n)return 1;}return n;}", 42),
  ("struct D{int* p;~D(){*p=0;}};using A=D[1][1];" ++
    "int main(){int n=42;const D& x=0[0[A{{{&n}}}]];return n;}", 42),
  ("struct D{int* p;~D(){++*p;}};using A=D[2];" ++
    "int main(){int n=0;const D& x=*(A{{&n},{&n}}+1);return n;}", 2),
  ("struct D{int* p;int i;~D(){*p=42;}};int main(){int n=0;int i=7;" ++
    "const int& r=true?D{&n,2}.i:i;return n;}", 42),
  ("struct D{int* p;int i;~D(){*p=42;}};int main(){int n=0;int i=7;" ++
    "const int& r=true?D{&n,2}.i:static_cast<int&&>(i);return n;}", 0),
  ("struct R{const int& a;};int main(){R x=R{42};return x.a;}", 42),
  ("struct R{const int& a;};struct E{R r;};int main(){E x[1]{{R{42}}};return x[0].r.a;}", 42),
  ("struct R{const int& a;};struct T{const R& r;};int main(){T x=T{R{42}};return x.r.a;}", 42),
  -- Only a non-reference member designates its containing temporary.
  (resultHolder ++ "struct E{D d;};int main(){int n=42;R x=R{E{D{&n}}.d};return n;}", 42),
  (resultHolder ++ "int main(){int n=42;R x=R{R{D{&n}}.d};return n;}", 0),
  (resultHolder ++ "int main(){int n=42;R x=R{*(&static_cast<const D&>(D{&n}))};return n;}", 0),
  (resultHolder ++ "using A=D[2];int main(){int n=42;R x=R{A{{&n},{&n}}[1]};return n;}", 42),
  (resultHolder ++ "using A=D[2];int main(){int n=42;R x=R{1[A{{&n},{&n}}]};return n;}", 42),
  (resultHolder ++ "int main(){int n=42;R x=R{n?static_cast<D&&>(D{&n}):static_cast<D&&>(D{&n})};return n;}", 42),
  (resultHolder ++ "int main(){int n=42;R x=R{(0,static_cast<const D&>(D{&n}))};return n;}", 42),
  ("struct R{const int& a;};int main(){const R& r=R{42};return r.a;}", 42),
  ("struct R{const int (&a)[2];};int main(){const R& r=R{{1,42}};return r.a[1];}", 42),
  ("struct R{const int& a;};struct S{const R& r;};int main(){S s{R{42}};return s.r.a;}", 42),
  ("struct D{int* p;~D(){*p=42;}};struct R{const D& d;int x;};int bad(){throw 1;}" ++
    "int main(){int n=0;try{const R& x=R{D{&n},bad()};}catch(int){}return n;}", 42),
  ("struct D{int* p;~D(){*p=42;}};struct R{const D& d;};" ++
    "int main(){int n=0;R* r=new R{D{&n}};int before=n;delete r;return before;}", 42),
  ("struct D{int* p;~D(){*p=42;}};struct R{const D& d;R(const D& x):d(x){}};" ++
    "int main(){int n=0;const R& r=R(D{&n});return n;}", 42),
  ("struct L{int& x; int d; L(int& n,int v):x(n),d(v){x=2*x+d;}~L(){x=2*x+d;}};" ++
    "struct O{L a;L b;O(int& n):b(n,1),a(n,0){}~O(){a.x+=2;}};" ++
    "int main(){int n=0;{O o(n);}return n;}", 14),
  ("struct L{int& x; L(int& n):x(n){} L(const L& l):x(l.x){x+=2;} L(L&& l):x(l.x){x+=5;}~L(){++x;}};" ++
    "struct O{L a;O(int& n):a(n){}};" ++
    "int main(){int n=0;{O a(n); O b(a); O c(static_cast<O&&>(b));}return n;}", 10),
  ("struct L{int x; L(int v):x(v){} ~L(){}};struct O{L a;int b=a.x+1;};" ++
    "int main(){O o{{6}};return o.b;}", 7),
  ("struct L{int x;L():x(3){}~L(){}};struct O{int b=5; L a;};int main(){ O o{};return o.b+o.a.x;}", 8),
  ("struct L{int x;L():x(5){} L(int a):x(a){} ~L(){}};struct O{L a;L b=L{7};};" ++
    "int main(){ O o;return o.a.x+o.b.x;}", 12),
  ("struct L{int x;}; struct O{L& a;};int main(){L v{4};O o{v};++o.a.x;return v.x;}", 5),
  ("struct L{int& x;int d;L(int& a,int b):x(a),d(b){}~L(){x=10*x+d;}};" ++
    "int main(){int x=0;{L v[2]{{x,1},{x,2}};}return x;}", 21),
  ("struct L{int x;L():x(4){}L(int a):x(a){}};int main(){L v[4]{{1},{2}};return v[2].x+v[3].x+v[0].x;}", 9),
  ("struct L{int x=3;~L(){}};int main(){int n=3;L* v=new L[n]{{7}};int r=(v+2)->x+v[0].x;delete[] v;return r;}", 10),
  ("struct L{int& n;L(int& x,int v):n(x){if(v==3)throw v;++n;}~L(){n+=10;}};" ++
    "int main(){int n=0;try{L v[3]{{n,1},{n,2},{n,3}};}catch(int x){n+=x;}return n;}", 25),
  ("struct L{int& n;L(int& x,int v):n(x){if(v==3)throw v;++n;}~L(){n+=10;}};" ++
    "struct O{L a;L b; O(int& n):a(n,1),b(n,3){}~O(){a.n+=40;}};" ++
    "int main(){int n=0;try{O o(n);}catch(int x){n+=x;}return n;}", 14),
  ("void f(int x){throw x;}int main(){try{try{f(4);}catch(int& e){++e;throw;}}catch(const int& e){return e;}catch(...){return 7;}}", 5),
  ("int main(){try{try{throw 4;}catch(int e){++e;throw;}}catch(int e){return e;}}", 4),
  ("int main(){int n=0;for(int i=0;i<3;++i){try{throw i;}catch(...){++n;continue;}}return n;}", 3),
  ("int f(int a,int b){return a+b;}int main(){try{return f(1,true?throw 6:2);}catch(int){return 7;}}", 7)]

private def baseCases : List (String × Int) := [
  ("struct V{int n;V(int x):n(x){}};struct L:virtual V{L():V(2){}};struct R:virtual V{R():V(3){}};" ++
    "struct D:L,R{D():V(5){}};int main(){D d;L& l=d;R& r=d;V& a=l;V& b=r;++a.n;return b.n+10*(&a==&b);}", 16),
  ("struct V{int n;};struct L:V{};struct R:V{};struct D:L,R{};" ++
    "int main(){D d{{{2}},{{3}}};L* l=&d;R* r=&d;V* a=l;V* b=r;return 10*(a!=b)+a->n+b->n;}", 15),
  ("struct V{virtual int f()const{return 2;}virtual int f(int x)const{return x;}};" ++
    "struct D:V{int f()const{return 7;}};int main(){D d;V& v=d;return v.f()+v.V::f()+v.f(3);}", 12),
  ("struct B{int& x;B(int& n):x(n){x=x*3+f();}virtual int f(){return 1;}virtual ~B(){x=x*3+f();}};" ++
    "struct D:B{int f(){return 2;}D(int& n):B(n){x=x*3+f();}~D(){x=x*3+f();}};" ++
    "int main(){int n=0;B* b=new D(n);delete b;return n;}", 52),
  ("struct V{virtual int f(){return 1;}};struct L:virtual V{};struct R:virtual V{int f(){return 4;}};" ++
    "struct D:L,R{};int main(){D d;L& l=d;return l.f();}", 4),
  ("struct A{int& n;A(int& x):n(x){++n;}~A(){n+=3;}};struct B{B(){throw 5;}};" ++
    "struct D:A,B{D(int& n):A(n),B(){}~D(){n+=8;}};int main(){int x=0;try{D d(x);}catch(int n){x+=n;}return x;}", 9)]

private def pointerQualifierCases : List (String × Int) := [
  ("struct T{int n;};struct I{T* p;I(T& t):p(&t){}I(const I& o):p(o.p){++p->n;}};" ++
    "int main(){T t{41};I x(t);I y(x);return t.n;}", 42),
  ("int read(const int* const& p){return *p;}int bump(int* const& p){return ++*p;}" ++
    "int main(){int n=19;int* const p=&n;const int* const q=p;int k=bump(p);return k+read(q);}", 40),
  ("struct T{int n;};struct A{T* p;T* const q;};T* copy(T* const p){return p;}" ++
    "int main(){T t{3};const A a{&t,&t};T*const x=a.p;T*const& r=a.q;T* const *pp=&x;" ++
    "++(*pp)->n;return copy(r)->n;}", 4)]

private def zeroCases : List (String × Int) := [
  ("struct R{int x;};int main(){R r{R{42}};return r.x;}", 42),
  ("struct R{int x;~R(){}};int main(){R* r=new R{R{42}};int x=r->x;delete r;return x;}", 42),
  ("struct E{int x;E(){x+=42;}};struct A{E e;};struct O{A a={A()};};int main(){O o=O();return o.a.e.x;}", 42),
  ("struct A{int n;};struct B{A a;};int main(){B b{A{42}};return b.a.n;}", 42),
  ("struct R{int x;R():x(19){}R(const R& y):x(y.x+1){}R(R&& y):x(y.x+3){}};" ++
    "int main(){R x;R y{x};R z{static_cast<R&&>(x)};return y.x+z.x;}", 42),
  (trivialValue, 42), (nestedValue, 6), (flatValue, 5),
  ("struct R{int n;R(){n+=3;}};struct O{R a[2];int b=a[0].n+a[1].n;};" ++
    "int main(){O* p=new O[2]();int k=p[0].b+p[1].b;delete[] p;return k;}", 12),
  ("struct R{int n;int y=7;};struct O{R r;int m;};int main(){O x=O();x.r.n+=x.r.y;return x.r.n+x.m;}", 7),
  ("struct B{int n;};struct D:B{int m;};int main(){D* p=new D();int n=p->n+p->m;delete p;return 42+n;}", 42),
  ("struct V{int n;V(){++n;}};struct L:virtual V{L(){n+=2;}};struct R:virtual V{R(){n+=4;}};" ++
    "struct D:L,R{int m;};int main(){D d{};return d.n+d.m;}", 7),
  ("struct Q{int n;Q(){if(n==0)throw 17;}};struct O{Q a[2];};" ++
    "int main(){try{O x=O();}catch(int e){return e;}return 0;}", 17),
  ("struct R{int n;};struct O{R a;O()=default;};int main(){O y;O x{};return x.a.n;}", 0),
  ("struct E{int* p;bool b;float f;double d;E(){}};struct O{E e;};" ++
    "int main(){O x=O();return !x.e.p+!x.e.b+!x.e.f+!x.e.d;}", 4),
  ("struct R{int n;int y=n+42;};struct O{R r;};int main(){O x=O();return x.r.y;}", 42),
  ("struct R{int* p;~R(){if(p)++*p;}};struct O{R a[2];};int main(){int n=0;" ++
    "{O o=O();o.a[0].p=&n;}return n;}", 1),
  ("struct E{int n;};struct I{E a[2];};struct O{I first;I rest[2];O():first(),rest(){}};" ++
    "int main(){O x;return x.first.a[0].n+x.rest[1].a[1].n+42;}", 42),
  ("struct R{int n;R(){n+=4;}};struct O{R v;int n;};" ++
    "int main(){O v[2]={O(),O()};return v[0].v.n+v[1].v.n+v[0].n;}", 8),
  ("struct T{int n;int& r;T():r(n){r+=4;}};struct D{T x[2];};" ++
    "int main(){D d=D();d.x[0].r+=1;return d.x[1].n+d.x[0].n;}", 9),
  ("struct R{int n;R(int x){n+=x;}~R(){}};struct O{R r=R(38);R a[1]{R(4)};};" ++
    "int main(){O o=O();return o.r.n+o.a[0].n;}", 42),
  ("struct R{int n;R(int x){n+=x;}~R(){}};struct O{int x;R r=(++x,R(9));R a[1]{(++x,R(4))};};" ++
    "int main(){O o=O();return o.r.n+o.a[0].n+o.x;}", 15),
  ("struct R{int x;R(){x+=42;}~R(){}};struct O{R r=R();};int main(){O o=O();return o.r.x;}", 42),
  ("struct R{int x;R(){x+=42;}~R(){}};struct O{R r[1]{R()};};int main(){O o=O();return o.r[0].x;}", 42)]

private def beforeLifetimeCases := [
  "struct D{~D(){}};struct X{D d;};int main(){X x;x.~X();return 0;}",
  classInput nestedValueClass "X x(42);int* p=&x.m.d.n;x.~X();return *p;",
  classInput nestedValueClass "X x(42);D* p=&x.m.d;::new (&x) X(p->n);return 0;",
  classInput nestedEntry "int n=0;X x(&n,1);::new (&x) X(&n,x.d.n);return 0;",
  classValue ++ "int main(){X x(42);X& r=x;r.~X();return x.n;}",
  "struct X{~X(){}};int main(){X x;X& r=x;r.~X();return 0;}",
  "struct X{};int main(){X x;X& r=x,&s=r;r.~X();s.~X();return 0;}",
  classInput classValue "X x(1);X& r=x,&s=r;::new (&r) X(s.n);return 0;",
  "struct X{int n;};int main(){X x{42};x.~X();return x.n;}",
  "struct X{~X(){}};int main(){X x;x.~X();return 0;}",
  "struct X{~X(){}};int main(){X x;x.~X();x.~X();return 0;}",
  classInput classValue "X x(1);::new (&x) X(x.n);return 0;",
  classInput classValue "X x(1);int* p=&x.n;::new (&x) X(*p);return 0;",
  classInput "struct X{X(int t){if(t)throw 1;}~X(){}};"
    "try{X x(0);::new (&x) X(1);}catch(int){}return 0;",
  "int main(){using I=int;int x=3;int& r=x;r.~I();return x;}",
  placed "int x=3;int& r=x;::new (&r) int(x);return 0;",
  placed "int x=3;int& r=x;try{::new (&r) int((throw 1,0));}catch(int){}return x;",
  "int main(){int a[2](a[1],42);return a[0];}",
  "struct R{int x,y;};int main(){R r(r.y,42);return r.x;}",
  "struct R{const int& n;};int main(){R r(42);return r.n;}",
  "union U{int x;int y;};int main(){U u{.y=u.y};return 0;}",
  "int main(){using I=int;int x=3;int* p=&x;x.~I();return *p;}",
  "int main(){using I=int;int x=3;int& r=x;x.~I();r=42;return 1;}",
  placed "int* p=nullptr;{int x=2;p=::new (&x) int(42);}return *p;",
  -- CWG 2721. Placement has already reused the storage when these
  -- initializers try to access the old value. These cases run only in Lean.
  placed "int x=3;::new (&x) int(x);",
  placed "int x=3;::new (&x) int{++x};",
  placed "int x=3;int* p=&x;::new (&x) int(*p);",
  placed "int x=3;int& r=x;::new (&x) int((r=42,0));",
  placed "int x=3;try{::new (&x) int(false?1:throw 2);}catch(int){return x;}return 0;",
  placed "int x=3;int* p=&x;try{::new (&x) int((throw 2,0));}catch(int){return *p;}return 0;",
  placed "using I=int;int x=3;int* p=::new (&x) int;x.~I();return *p;",
  "int main(){int x=x;return x;}",
  "int main(){int* p=p;return p==nullptr;}",
  "struct E{int n;};int main(){E e{e.n};return e.n;}",
  "int main(){int a[2]={a[1],42};return a[0];}",
  "int main(){int a[2][2]{{a[1][0],42}};return a[0][0];}",
  "int main(){int a[2]{(a[1]=41),42};return a[0];}",
  "int main(){int a[2][2]{{(a[1][0]=41),42},{1}};return a[0][0];}",
  "struct E{int n;E(int i):n(i){}};int main(){E a[2]{a[1].n,42};return a[0].n;}"]

private def indeterminateCases := [
  classInput nestedTrivial "X x;x.d.n=42;::new (&x) X;return x.d.n;",
  classInput "struct X{int n;X()=default;};" "X x;x.n=42;::new (&x) X;return x.n;",
  placed "int x=3;int& r=x;::new (&r) int;return x;",
  -- A bare placement has completed, so the first read fails for its
  -- indeterminate value, independently of any value in the former object.
  placed "int x=42;::new (&x) int;return x;",
  placed "int x=42;int* p=&x;::new (&x) int;return *p;",
  placed "int x=42;int& r=x;::new (&x) int;return r;",
  placed "int x=42;int* p=::new (&x) int;return *p;",
  placed "int x=42;::new (&x) int;++x;return x;",
  placed "int x=0;::new (&x) int(42);::new (&x) int;return x;",
  "int main(){int x;return x;}",
  "int main(){int* p;return p==nullptr;}",
  "int main(){double a[3];a[0]=1.5;return int(a[1]);}",
  "int main(){int a[2][3];a[1][0]=42;return a[0][0];}",
  "int main(){int n=2;auto a=new int[n][3];a[0][0]=42;return a[1][0];}",
  "struct C{int n;};int main(){int n=2;auto a=new C[n][3];return a[1][0].n;}",
  "struct A{int a[3];};int main(){A x;x.a[0]=1;return x.a[1];}",
  "struct A{int a[2][3];};int main(){A x;x.a[0][0]=1;return x.a[1][0];}",
  "struct Q{int n;};struct O{Q q;};int main(){O o;return o.q.n;}",
  "struct T{int n;};struct R{int y;R(){T t;y=t.n;}};struct O{R r;};int main(){O x=O();return x.r.y;}",
  "struct R{int n;R(int x){n+=x;}~R(){}};struct O{R r=(R(9),R(8));};int main(){O o=O();return o.r.n;}"]

private def localCases : List (String × Int) := [
  (classInput deletedDefault "X x(1);::new (&x) X(42);return x.d.n;", 42),
  (classInput deletedCopy "X x(1);::new (&x) X(42);return x.d.n;", 42),
  (deletedReferenceDefault, 42),
  -- [class.copy.ctor]/10. A deleted defaulted move constructor is
  -- ignored in overload resolution. The selected copy increments n.
  ("struct D{int n;D(int i):n(i){}D(const D& x):n(x.n+1){}D(D&&)=delete;};" ++
   "struct X{D d;X(int i):d(i){}X(const X&)=default;X(X&&)=default;};" ++
   "int main(){X x(41);X y(static_cast<X&&>(x));return y.d.n;}", 42),
  (classInput nestedEntry "int n=0;{X x(&n,2);x.~X();::new (&x) X(&n,40);}return n;", 42),
  (classInput nestedEntry "int n=0;{X x(&n,7);::new (&x) X(&n,42);}return n;", 42),
  (classInput nestedValueClass ("X x(1);X& r=x;D& d=x.m.d;M* m=&x.m;int* p=&d.n;" ++
    "r.~X();::new (&r) X(40);++*p;++d.n;return m->d.n;"), 42),
  (classInput nestedTrivial "X x;x.d.n=7;::new (&x) X();return x.d.n+42;", 42),
  (classInput "struct D{int& r;D(int& a):r(a){}};struct X{D d;X(int& a):d(a){}};"
    "int a=40,b=2;X x(a);int& r=x.d.r;::new (&x) X(b);return r+x.d.r;", 42),
  (classInput ("struct D{int n;D(int i):n(i){}D(const D& d):n(d.n+1){}};" ++
    "struct X{D d;X(int i):d(i){}};")
    "X x(1),y(41);D* p=&x.d;::new (&x) X(y);return p->n;", 42),
  (classInput ("struct D{int* p;int n;D(int* q,int i):p(q),n(i){}~D(){if(n)*p=10*(*p)+n;}};" ++
    "struct X{D a,b;X(int* p,int i,int j):a(p,i),b(p,j){}};")
    "int c=0;{X x(&c,2,4);x.~X();::new (&x) X(&c,0,0);}return c;", 42),
  (classInput ("struct D{int* p;int n;D(int* q,int i):p(q),n(i){if(i<0)throw -i;}~D(){*p+=n;}};" ++
    "struct X{D a,b;X(int* p,int i,int j):a(p,i),b(p,j){}};")
    ("int c=0;{X x(&c,5,7);try{::new (&x) X(&c,2,-40);}" ++
     "catch(int n){::new (&x) X(&c,0,n);}}return c;"), 42),
  (classInput (nestedThrowDtor ++ "struct X{D d;X(int i):d(i){}};") nestedThrowBody, 42),
  (classInput (nestedThrowDtor ++ "struct X{D d;X(int i):d(i){}~X()=default;};") nestedThrowBody, 42),
  (classInput "struct D{int n;};struct X{D d;X(int i):d{i}{}};"
    "X x(7);int* p=&x.d.n;::new (&x) X(42);return *p;", 42),
  (classInput ("struct D{int* p;int n;D(int* q,int i):p(q),n(i){}~D(){*p+=n;}};" ++
    "struct X{D d;X(int* q,int i):d(q,i){if(i==2)throw 40;}};")
    ("int c=0;{X x(&c,5);try{::new (&x) X(&c,2);}" ++
     "catch(int i){::new (&x) X(&c,i);}}return c;"), 42),
  (classInput "struct D{int n=42;~D(){}};struct X{D d;};"
    "X x;int* p=&x.d.n;x.d.n=1;x.~X();::new (&x) X;return *p;", 42),
  (classReferenceSource, 42),
  ("struct X{};int main(){X x;X& r=x;r.~X();return 42;}", 42),
  (classInput classValue "X x(0);X& r=x;::new (&r) X(42);return x.n;", 42),
  (classInput classValue ("X x(1),y(2);X& r=false?x:y;int* p=&r.n;" ++
    "{X y(0);X* q=::new (&r) X(41);if(q!=&r||y.n)return 0;}return *p+x.n;"), 42),
  (classInput classEntry ("int c=0;{X x(&c,2);X& a=x,&b=a;a.~X();" ++
    "::new (&b) X(&c,40);}return c;"), 42),
  (classInput classEntry ("int c=0;{X x(&c,5),y(&c,2);{X& r=false?x:y;" ++
    "::new (&r) X(&c,37);}if(c)return 0;}return c;"), 42),
  (classInput "struct X{int& r;X(int& i):r(i){}};"
    "int a=40,b=2;X x(a);X& r=x;int& i=r.r;::new (&r) X(b);return i+x.r;", 42),
  (classInput "struct X{int n;X(int i):n(i){if(i<0)throw -i;}~X(){}};"
    ("X x(1);X& a=x,&b=a;try{::new (&a) X(-42);}" ++
     "catch(int n){::new (&b) X(n);}return x.n;"), 42),
  ("struct X{int n;};int main(){X x{2};x.~X();return 42;}", 42),
  ("struct X{~X()=default;};int main(){X x;x.~X();return 42;}", 42),
  (classInput classEntry "int c=0;{X x(&c,1);x.~X();::new (&x) X(&c,41u);}return c;", 42),
  (classInput classEntry "int c=0;{X x(&c,0);::new (&x) X{&c,42};}return c;", 42),
  (classInput classValue "X x(0);int* p=&x.n;x.~X();X* q=::new (&x) X(41);++q->n;return *p;", 42),
  (classInput "struct X{int& r;X(int& i):r(i){}};"
    "int a=0,b=2;X x(a);int& r=x.r;::new (&x) X(b);r=40;return x.r+a;", 42),
  (classInput "struct X{int n;X()=default;};" "X x;x.n=9;::new (&x) X();return x.n+42;", 42),
  (classInput "struct X{int n=42;X()=default;};" "X x;x.n=9;::new (&x) X;return x.n;", 42),
  (classInput "struct X{int n;X(int i):n(i){if(i<0)throw -i;}~X(){}};"
    "X x(0);try{::new (&x) X(-42);}catch(int n){::new (&x) X(n);}return x.n;", 42),
  (classInput classEntry ("int n=0;{X x(&n,2);x.~X();try{::new (&x) X(&n,(throw 40,0));}" ++
    "catch(int t){::new (&x) X(&n,t);}}return n;"), 42),
  (placed "int x=3;int& r=x;::new (&r) int(42);return x;", 42),
  (placed "int x=3;int& r=x;::new (&r) int;x=42;return r;", 42),
  (placed "using I=int;int x=3;int& r=x,&s=r;r.~I();::new (&s) int{42};return x;", 42),
  (placed ("int x=2,y=9,n=0;int& a=(x),&b=y;int& r=(++n==1?b:(a));" ++
    "::new ((&(r))) int(39);return x+y+n;"), 42),
  (placed "int x=1,y=2;int& r=(false?y:x);{int x=0;::new (&r) int(40);}return x+y;", 42),
  (placed ("int x=1;int& r=x;try{::new (&r) int((throw 42,0));}" ++
    "catch(int i){::new (&x) int(i);}return r;"), 42),
  ("int main(){using I=int;int x=3;int* p=&x;x.~I();return p==&x?42:0;}", 42),
  (placed ("using I=int;int x=1;int* p=&x;int& r=x;x.~I();if(&r!=p)return 0;" ++
    "int* q=::new (&x) int{42};return q==p && x==*q?r:0;"), 42),
  (placed "int x;int* p=::new (&x) int(42);return *p;", 42),
  (placed "int x=3;::new (&x) int;x=42;return x;", 42),
  (placed "int x;*::new (&x) int=42;return x;", 42),
  (placed ("int x=3;int* p=&x;int& r=x;int* q=::new (&x) int;" ++
    "if(p!=q || &r!=q)return 0;*p=42;return r;"), 42),
  (placed "using I=int;int x=3;int& r=x;x.~I();int* p=::new (&x) int;r=42;return *p;", 42),
  (placed "int x=3;::new (&x) int;::new (&x) int{};return x;", 0),
  (placed "int x=3;::new (&x) int;::new (&x) int();return x;", 0),
  (placed ("int x=3;try{::new (&x) int((throw 42,0));}" ++
    "catch(int n){int* p=::new (&x) int;*p=n;}return x;"), 42),
  (placed "int x=3;int& r=x;{::new (&x) int();}return r+42;", 42),
  (placed "using I=int;int x=3;return (x.~I(),::new (&x) int{},x+42);", 42),
  (placed "int x=1;int& r=x;{int x=5;::new (&x) int(41);r+=x;}return x;", 42),
  (placed "int x=2;int* p=&x;for(int i=0;i<3;i++){::new (&x) int(41);++x;}return *p;", 42),
  (placed "int x=3;::new (&x) int(42u);return x;", 42),
  (placed "int x=3;::new (&x) int{42u};return x;", 42),
  (placed "int x=3;double d=42.75;::new (&x) int(d);return x;", 42),
  (placed "int x=3;int n=0;::new (&x) int{true?(++n,41):x};return x+n;", 42),
  (placed "int x=3;int* p=&x;int& r=x;int* q=::new (&x) int(&r==p?42:0);return q==p?r:0;", 42),
  (placed "int x=1;int y=2;::new (&x) int(*::new (&y) int(40)+2);return x;", 42),
  (placed "int x=42;if(false){::new (&x) int(x);}return x;", 42),
  (placed ("int x=1;int n=0;try{::new (&x) int((++n,throw 41,0));}" ++
    "catch(int i){return *::new (&x) int(i+n);}return 0;"), 42),
  (placed ("int x=1;int* p=&x;try{::new (&x) int(false?0:throw 40);}" ++
    "catch(int i){if(p!=&x)return 0;::new (&x) int{i+2};}return x;"), 42),
  (placed ("int x=1,y=2;try{::new (&x) int(*::new (&y) int((throw 40,0)));}" ++
    "catch(int n){::new (&x) int(n);::new (&y) int(2);}return x+y;"), 42),
  ("struct E{int x;~E(){}};int main(){return E{E{42}.x}.x;}", 42),
  ("struct E{int& log;int n;~E(){log=10*log+n;}};" ++
    "int main(){int log=0;E{log,E{log,2}.n+2};return log;}", 42),
  (dmiTemporary ++ "int f(const E& e,int& n){return e.y+n;}" ++
    "int main(){int n=0;int v=f(E{n},n);return n-v;}", 42),
  (dmiAggregate, 42),
  (dmiTemporary ++ "int main(){int n=0;E e[2]{{n},{n}};return n-e[1].y;}", 42),
  ("struct T{int& n;~T(){n=42;}};struct E{int& n;int x=T{n}.n;int y=n;E(int& k):n(k){}};" ++
    "int main(){int n=0;E e(n);return e.y;}", 42),
  (selfAddress, 42), (selfRecord, 42), (selfAggregate, 42),
  ("constexpr int f(const int* p){return p!=nullptr?42:1;}" ++
    "int main(){constexpr int n=f(&n);return n;}", 42),
  ("int main(){const int x=&x==&x?42:0;return x;}", 42),
  ("int* own(int** p,int**& q,int* x){q=p;return x;}" ++
    "int main(){int n=42;int** q=nullptr;int* p=own(&p,q,&n);return q==&p?**q:1;}", 42),
  ("int f(int n,int* parent){int x=n==0?6:f(n-1,&x)+6;return &x==parent?99:x;}" ++
    "int main(){return f(6,nullptr);}", 42),
  ("struct E{E* p;int n;E(E* p):p(p),n(42){}~E(){}};" ++
    "int main(){bool b=true;E e=b?E(&e):E(nullptr);return e.p==&e?e.n:1;}", 42),
  ("struct E{E* p;E(E* a):p(a){}~E(){}};int main(){bool b=true;" ++
    "try{E e=b?E(&e):throw 13;return e.p==&e?42:1;}catch(int x){return x;}}", 42),
  ("struct E{E* p;E(E* a):p(a){}~E(){}};int main(){bool b=true;" ++
    "try{E e=b?throw 42:E(&e);return e.p==&e?13:1;}catch(int x){return x;}}", 42),
  ("struct E{E* p;int n;E(E* p):p(p),n(42){}~E(){}};" ++
    "int main(){E e=(E(nullptr),E(&e));return e.p==&e?e.n:1;}", 42),
  ("struct E{int* n;E(E* p,int& x):n(&x){if(p==this)throw 42;}~E(){++*n;}};" ++
    "int main(){int n=0;try{E e(&e,n);}catch(int x){return x+n;}return 1;}", 42),
  ("struct S{int* p;int n;};int main(){S s{&s.n,42};return *s.p;}", 42),
  ("struct E{int n;int m;};int main(){E e{41,e.n+1};return e.m;}", 42),
  ("struct T{int* p;int* q;~T(){*q=*p;}};int main(){int n=0;int x=(T{&x,&n},42);return n;}", 42),
  ("struct T{int* p;~T(){*p=42;}};int main(){int n=(T{&n},1);return n;}", 42),
  (localSource, 42),
  ("int main(){int a[]{42,a[0]};return a[1];}", 42),
  ("int main(){int a[][2]{{42},{a[0][0]}};return a[1][0];}", 42),
  ("struct E{int n;E(int i):n(i){}};int main(){E a[]{41,a[0].n+1};return a[1].n;}", 42),
  ("int main(){int x=42;int *v[]{&x,v[0]};return *v[1];}", 42),
  ("int main(){int a[]{42,(a)[0]};return a[1];}", 42),
  ("constexpr int f(){int x;x=42;return x;}int main(){constexpr int v=f();return v;}", 42),
  ("constexpr int f(int n){auto p=new int[n](42); int r=p[0]; delete[] p; return r;}" ++
    "int main(){constexpr int x=f(1);return x;}", 42),
  ("constexpr int f(){int a[2]{20,a[0]+2};return a[1]+a[0];}int main(){constexpr int v=f();return v;}", 42),
  ("int main(){int x;int* p;int** q;q=&p;*q=&x;**q=42;return x;}", 42),
  ("int main(){bool b;unsigned int n;long x;unsigned long y;float f;double d;" ++
    "b=true;n=7;x=6;y=6;f=2.5f;d=20.5;return b?int(n+x+y+f+d):0;}", 42),
  ("int main(){int a[4];int& r=a[3];r=42;return a[3];}", 42),
  ("int main(){int a[2][3];int(*r)[3];r=a;r[1][2]=42;return a[1][2];}", 42),
  ("int main(){int x;int* a[3];a[1]=&x;*a[1]=42;return x;}", 42),
  ("int main(){int a[4]={20,a[0]+2};return a[0]+a[1]+a[3];}", 42),
  ("int main(){int* p=nullptr;int a[2]{(p=&a[1],1),42};return *p;}", 42),
  ("int main(){int a[2]={20,a[0]+=2};return a[0]+a[1]-2;}", 42),
  ("int main(){int a[2][2]{{18,a[0][0]+1},{a[0][1]+1,a[1][0]+1}};return a[1][1]*2;}", 42),
  ("int main(){int a[2][2][2]{{{20},{a[0][0][0]+1}},{{a[0][1][0]*2}}};" ++
    "return a[1][0][0]+a[1][1][0];}", 42),
  ("struct E{int n;E(int x):n(x){}};int main(){E a[2][2]{{39,a[0][0].n+1}," ++
    "{a[0][1].n+1,a[1][0].n+1}};return a[1][1].n;}", 42),
  ("int f(int n){int a[2]{n,n==0?0:f(n-1)+a[0]};return a[1];}int main(){return f(6)*2;}", 42),
  ("struct E{int& n;int d;E(int& x,int i):n(x),d(i){}~E(){n=10*n+d;}};" ++
    "int main(){int n=0;{E a[2]{{n,2},{n,a[0].d*2}};}return n;}", 42),
  ("struct E{int& n;int d;E(int& x,int i):n(x),d(i){if(i==3)throw 42;}~E(){n=10*n+d;}};" ++
    "int main(){int n=0;try{E a[3]{{n,1},{n,a[0].d+1},{n,a[1].d+1}};}" ++
    "catch(int v){return n==21?v:1;}return 2;}", 42),
  ("struct E{int n;E(int x):n(x){}~E(){}};int main(){int a[2]={E(40).n,a[0]+E(2).n};return a[1];}", 42),
  ("int main(){int n=0;for(int k=0;k<3;++k){int a[2]={k,a[0]+13};n+=a[1];}return n;}", 42),
  ("struct E{int n;E(int x):n(x){}E(const E& x):n(x.n+1){}};int main(){E a[2]{41,a[0]};return a[1].n;}", 42)]

private def standaloneCases : List (String × Int) := [
  ("int main(){int n=0;int* p=new int[n]();delete[] p;return 42;}", 42),
  ("int main(){int n=3;int* p=new int[n](40,2);int r=p[0]+p[1]+p[2];delete[] p;return r;}", 42),
  ("int main(){int n=1;auto p=new int[n][2]({40,2});int r=p[0][0]+p[0][1];delete[] p;return r;}", 42),
  ("int main(){auto p=new int[](40,2);int r=p[0]+p[1];delete[] p;return r;}", 42),
  ("int main(){int n=1;try{auto p=new int[n](1,2);delete[] p;}catch(...){return 42;}return 0;}", 42),
  ("struct T{int x;}; int main(){int n=-1;try{auto p=new T[n];delete[] p;}catch(...){return 42;}return 0;}", 42),
  ("int main(){int n=1;try{auto p=new int[n][2]{{1},{2}};delete[] p;}catch(...){return 42;}return 0;}", 42),
  ("struct T{int x;};int main(){int n=0;try{auto p=new T[n](T{1});delete[] p;}catch(...){return 42;}return 0;}", 42),
  ("int bound(){throw 42;}int fail(){throw 0;}int main(){try{int* p=new int[bound()](fail());" ++
    "delete[] p;}catch(int i){return i;}return 0;}", 42),
  ("int fail(){throw 42;}int main(){int n=2;try{auto p=new int[n](1,fail());delete[] p;}" ++
    "catch(int i){return i;}catch(...){return 0;}return 0;}", 42),
  ("int main(){const int(&a)[2]={0,42};return a[1];}", 42),
  ("int main(){using A=int[3];const int& r=A{42,1,2}[0];return r;}", 42),
  (standaloneSource, 42),
  ("int main(){int n=0;int a[2][2]{{++n,++n},{++n,++n}};return a[1][1]*10+a[0][1];}", 42),
  ("int main(){int n=2;auto p=new int[n++][3]{{n},{39}};int v=p[0][0]+p[1][0];delete[] p;return v;}", 42),
  ("int main(){auto p=new int[][2]{{42},{1}};int v=p[0][0]+p[1][1];delete[] p;return v;}", 42),
  ("int main(){int n=2;auto p=new int[n][2][3]();int v=p[1][1][1];delete[] p;return 42+v;}", 42),
  ("int main(){int n=0;auto p=new int[n][3]{};delete[] p;auto q=new int[0][2]{};delete[] q;return 42;}", 42),
  ("struct C{int n;C(){n+=21;}};struct O{C c;};int main(){int n=2;auto p=new O[n][2]();" ++
    "int v=p[0][1].c.n+p[1][0].c.n;delete[] p;return v;}", 42),
  ("int main(){const int (&a)[2][3]={{18,1},{2,21}};return a[0][0]+a[0][1]+a[1][0]+a[1][1]+a[1][2];}", 42),
  ("struct E{int& n;int d;E(int& n,int d):n(n),d(d){}~E(){n=10*n+d;}};" ++
    "int main(){int n=0;{const E(&a)[2][2]={{{n,1},{n,2}},{{n,3},{n,4}}};" ++
    "if(n!=0)return 1;}return n==4321?42:2;}", 42),
  ("int main(){using A=int[2][3];const int(&r)[3]=A{{1},{42}}[1];return r[0];}", 42),
  ("struct E{int n;E(int n):n(n){}~E(){}};int at(const E(&r)[2][2]){return r[1][1].n;}" ++
    "int main(){return at({{1,2},{3,42}});}", 42),
  ("int main(){int a[2][3][4]{};int(*p)[3][4]=a;int(*q)[4]=p[1];q[2][3]=42;return a[1][2][3];}", 42),
  ("int main(){int* p[2][3]{};int n=42;p[0][1]=&n;int*(*q)[3]=p;return *q[0][1]+bool(q[1][1]);}", 42),
  ("struct E{int d;int* n;E():d(0),n(nullptr){}~E(){if(n)*n=10**n+d;}};" ++
    "int main(){int n=0;auto p=new E[2][2];for(int j=0;j<4;++j){E& e=p[j/2][j%2];" ++
    "e.d=j+1;e.n=&n;}delete[] p;return n==4321?42:1;}", 42)]

private def matrixCases : List (String × Int) := [
  (matrixSource, 4),
  (matrixRefs, 42),
  ("struct M{int a[2][3];int(&row(int i))[3]{return a[i];}};struct V{int(&r)[3];};" ++
    "int main(){M m{};V x{m.row(1)};V y=x;y.r[2]=42;return m.a[1][2];}", 42),
  ("struct M{int a[2][3];~M(){}};int main(){const int(&r)[3]=M{{{1},{42}}}.a[1];return r[0];}", 42),
  ("struct M{int a[2][3];};int main(){M m{};int(&&r)[3]=static_cast<int(&&)[3]>(m.a[1]);" ++
    "r[0]=42;return m.a[1][0];}", 42),
  ("int main(){int a[2]={1,42};int(*p)[2]=&a;return (*p)[1];}", 42),
  ("struct E{int n;E(int n):n(n){}};int main(){E e[2]={1,42};E(*p)[2]=&e;return (*p)[1].n;}", 42),
  ("struct E{int n;E():n(7){}E(int i):n(i){}};struct M{E m[2][3]{{1,2}};};" ++
    "int main(){M a;E(*p)[3]=a.m;return p[0][0].n+p[0][2].n+p[1][1].n;}", 15),
  ("struct M{int m[2][3];};int main(){M x{};int(*p)[2][3]=&x.m;(*p)[1][2]=42;return x.m[1][2];}", 42),
  ("struct M{int a[2][3];};int main(){const int& r=M{{{1},{42}}}.a[1][0];return r;}", 42),
  ("struct E{int n;E(int i):n(i){}E(const E& x):n(x.n+1){}E(E&& x):n(x.n+2){x.n=0;}};" ++
    "struct M{E a[2][2];};int main(){M x{{{{1},{2}},{{3},{4}}}};M y=x;M z=static_cast<M&&>(y);" ++
    "return y.a[1][0].n+z.a[1][1].n+x.a[0][1].n;}", 9),
  ("struct E{int& n;int d;E(int& x,int i):n(x),d(i){if(i==4)throw 4;}~E(){n=5*n+d;}};" ++
    "struct M{E a[2][2];M(int& n):a{{{n,1},{n,2}},{{n,3},{n,4}}}{}};" ++
    "int main(){int n=0;try{M m(n);}catch(int d){return n+d;}return 0;}", 90),
  ("struct R{int n;R(){n+=2;}};struct M{R a[2][3];};" ++
    "int main(){M x=M();return x.a[0][1].n+x.a[1][2].n;}", 4),
  ("struct M{int a[2][3];};int main(){M x{};int(*p)[3]=x.a;" ++
    "unsigned long i=reinterpret_cast<unsigned long>(p+1);int(*q)[3]=reinterpret_cast<int(*)[3]>(i);" ++
    "(*q)[1]=42;return x.a[1][1];}", 42),
  ("struct M{int a[2][3];int n;M():a{{4,a[0][0]+1},{a[0][1]+2}},n(a[1][0]+a[1][2]){}};" ++
    "int main(){M x;return x.n;}", 7),
  ("struct A{int a[2][3];int(*row())[3]{return a;}};int(*pass(int(*p)[3]))[3]{return p+1;}" ++
    "int val(int(*p)[3]){return p[0][1];}int main(){A a{{{1,2},{3,4}}};return val(pass(a.row()));}", 4),
  ("struct A{int t[2][3][4];};int main(){A a{{{{1,2}},{{3,4}}}};int(*p)[3][4]=a.t;" ++
    "int(*q)[4]=p[1];A b=a;return q[0][0]+q[0][1]+b.t[0][0][0];}", 8),
  ("struct A{int a[2][3]={{5}};int n=a[1][0]+a[0][0];};" ++
    "int main(){A* p=new A();int k=p->n;delete p;return k;}", 5)]

private def memberArrayCases : List (String × Int) := [
  ("struct A{int a[128];};int main(){A x{{3,4}};x.a[127]=5;A y=x;A z=static_cast<A&&>(y);" ++
    "++z.a[127];return x.a[127]+y.a[1]+z.a[127];}", 15),
  (copyOnly, 17),
  ("struct E{int n;};struct A{E a[40];};int main(){A x{};x.a[39].n=9;A y=x;" ++
    "++y.a[39].n;return y.a[39].n+x.a[39].n;}", 19),
  ("struct A{int* p[37];};int main(){int n=13;A a{{&n}};A b=static_cast<A&&>(a);" ++
    "++*b.p[0];return *a.p[0]+!b.p[36];}", 15),
  ("struct E{int& n;int d;E(int& x,int i):n(x),d(i){}E(const E& e):n(e.n),d(e.d){if(d==3)throw 5;}" ++
    "~E(){n+=d;}};struct A{E a[3];};int main(){int n=0;A x{{{n,1},{n,2},{n,3}}};" ++
    "try{A y=x;}catch(int v){return n+v;}return 0;}", 8),
  ("struct A{int a[3];A():a{5,a[0]+4}{}};int main(){A x;return x.a[0]+x.a[1]+x.a[2];}", 14),
  ("struct A{int a[2];int i;A(){a[0]=6;a[1]=5;i=3;}};int main(){A x;int *p=x.a;return *(p+1)+x.i;}", 8),
  ("struct A{int a[3];A()=default;};int main(){A x{};return x.a[1];}", 0),
  ("struct A{int a[2]={3};int i;A()=default;};int main(){A x{};return x.a[0]+x.a[1]+x.i;}", 3),
  ("struct A{int a[3]={2,4};int i=a[0]+a[1];};int main(){A x{};A y{{4}};return x.i+x.a[2]+y.i+y.a[1];}", 10),
  ("struct A{float a[2];bool b[2];int* p[2];};int main(){A x{{1.5f},{true},{nullptr}};" ++
    "return int(x.a[0]+x.a[1])+x.b[0]+x.b[1]+!x.p[1];}", 3),
  ("struct A{int a[2];};int main(){A x{{3,7}};A y=x;A z=static_cast<A&&>(y);" ++
    "++z.a[0];return x.a[0]+y.a[0]+z.a[0];}", 10),
  ("struct E{int n;E():n(7){}E(int x):n(x){}};struct A{E a[2]{{3}};};" ++
    "int main(){A x;A y{{{6}}};return x.a[0].n+x.a[1].n+y.a[0].n+y.a[1].n;}", 23),
  ("struct E{int n;E(int x):n(x){} E(const E& o):n(o.n+1){} E(E&& o):n(o.n+2){o.n=0;}};" ++
    "struct A{E a[2];};int main(){A x{{{3},{7}}};A y=x;A z=static_cast<A&&>(y);" ++
    "return x.a[0].n+y.a[1].n+z.a[0].n+z.a[1].n;}", 19),
  ("struct E{int& n;int d;E(int& x,int y):n(x),d(y){if(y==3)throw y;}~E(){n=10*n+d;}};" ++
    "struct A{E a[3];A(int& n):a{{n,1},{n,2},{n,3}}{}~A(){a[0].n+=90;}};" ++
    "int main(){int n=0;try{A x(n);}catch(int d){n+=d;}return n;}", 24),
  ("struct E{int* p;E():p(nullptr){throw 4;}E(int& n):p(&n){}~E(){++*p;}};" ++
    "struct A{E a[3];A(int& n):a{{n},{n}}{}};" ++
    "int main(){int n=0;try{A* x=new A(n);delete x;}catch(int d){n+=d;}return n;}", 6),
  ("struct E{int n;E(int x):n(x){}};struct A{E a[2];A():a{{2},{a[0].n+3}}{}};" ++
    "int main(){A x;return x.a[1].n;}", 5),
  ("struct A{int a[3];A():a(){}};int main(){A x;return x.a[1];}", 0),
  ("struct A{int a[2]={2};int b[2];};int main(){A x{};return x.a[0]+x.b[1];}", 2),
  ("struct S{int a[2];~S(){}};int main(){const int& ref=S{{0,42}}.a[1];return ref;}", 42),
  ("struct Elem{int n;~Elem(){}};struct S{Elem a[2];};" ++
    "int main(){const Elem& ref=S{{{0},{42}}}.a[1];return ref.n;}", 42)]

private def languageCases : List (String × Int) := [
  (templatePhase, 27),
  ("template<class T> int bump(T x){return ++x;}" ++
    "int main(){int n=1;int a=bump<int>(n);int b=bump<int&>(n);return a+b+n;}", 6),
  ("template<class T> int score(const T& x){return x+1;}" ++
    "template<> int score<unsigned int>(const unsigned int& x){return x+3;}" ++
    "int main(){int n=4;unsigned int m=n;return score(n)+score(m);}", 12),
  ("constexpr int phase(){return __builtin_is_constant_evaluated()?3:9;}" ++
    "constexpr int f(int n){int x=0;for(int i=0;i<n;i++) x+=phase();return x;}" ++
    "int main(){constexpr int a=f(2);int b=f(2);return a+b;}", 24),
  ("constexpr int inc(int& n){return ++n;}constexpr int sum(int x){int y=inc(x);return y+x;}" ++
    "int main(){constexpr int n=sum(4);constexpr int m=sum(n);return n+m;}", 32),
  (floatBits, 1),
  ("int main(){float x=-0.0f;double y=x;" ++
    "return 1+(__builtin_bit_cast(unsigned long,y)==9223372036854775808ul)+(!y);}", 3),
  ("int main(){double x=__builtin_bit_cast(double,0x7ff8000000000001ul);" ++
    "return (x!=x)+2*(x==x)+4*bool(x);}", 5),
  ("int main(){float x=__builtin_bit_cast(float,1u);float y=x+x;return __builtin_bit_cast(unsigned int,y);}", 2),
  ("int main(){double x=0.1;float y=x;return __builtin_bit_cast(unsigned int,y)==1036831949u;}", 1),
  ("int main(){constexpr float x=1.5f;constexpr unsigned int y=__builtin_bit_cast(unsigned int,x);" ++
    "return y==1069547520u;}", 1),
  ("int main(){float a[2]{};double x{};return (!x)+(!a[0])+(!a[1]);}", 3)]

private def aggregateException : IO Unit := do
  let p ← IO.ofExcept (← read ("struct E{int n;};\nint main(){try{throw E{42};}" ++
    "catch(int i){return i;}catch(const E& e){return e.n;}catch(...){return 1;}}"))
  let [record] := p.records | throw (IO.userError "missing aggregate exception")
  let [field] := record.fields | throw (IO.userError "missing exception field")
  let [.attempt (.block [.eval (.cleanup _ (.raise i (some (.cast c "NoOp"
          (.aggregate t .braces [.lit _ 42])))))])
        [(some x, _), (some e, .block [.ret (some (.cast _ "LValueToRValue"
          (.member _ (.var receiver id) member)))]), (none, _)]] ← body p
    | throw (IO.userError "exception aggregate, cleanup boundary or handler order")
  expect (i.ty == .void && i.atLoc.endsWith ":2:16" && t.ty == .record "E" &&
    t.cat == .prvalue && c.ty == t.ty && c.cat == .prvalue) "wrong class throw type"
  expect (x.ty == .int && !x.isRef && e.isRef && e.ty == t.ty && e.id == id &&
    x.id != id && receiver.ty == e.ty && receiver.cat == .lvalue && member == field.id)
    "lost handler reference or member identity"

private def constructedException : IO Unit := do
  let p ← IO.ofExcept (← read ("struct E{int n;E(int k):n(k){}~E(){}};" ++
    "int main(){try{throw E(41);}catch(E& e){++e.n;throw;}}"))
  let [record] := p.records | throw (IO.userError "missing constructed exception")
  let some dtor := record.dtor | throw (IO.userError "missing exception destructor")
  let [.attempt (.block [.eval (.cleanup _ (.raise _ (some (.cast c "CXXBindTemporaryExpr"
          (.construct t ctor [.lit _ 41])))))])
        [(some e, .block [.eval (.unary _ "++" false (.member _ (.var _ id) _)),
                          .eval (.raise _ none)])]] ← body p
    | throw (IO.userError "lost exception construction, reference mutation or bare rethrow")
  expect (c.ty == .record "E" && c.ty == t.ty && c.cat == .prvalue && t.cat == .prvalue &&
    e.ty == t.ty && e.isRef && id == e.id) "wrong class exception or rethrow binding"
  expect (ctor != dtor && [ctor, dtor].all (fun name => p.funcs.any (·.name == name)))
    "unresolved exception constructor or destructor"

private def exceptionSpecs : IO Unit := do
  let p ← IO.ofExcept (← read ("struct L{~L() noexcept(false){throw 1;}};" ++
    "struct O{L l;~O() noexcept=default;}; int fail(){throw 1;}" ++
    "struct A{int n=fail();A() noexcept=default;};int main(){O o;A a;}"))
  for (name, spec) in [("L",false), ("O",true)] do
    let some r := p.records.find? (·.name == name) | throw (IO.userError "missing record")
    let some d := r.dtor | throw (IO.userError "missing destructor")
    let some fn := p.funcs.find? (·.name == d) | throw (IO.userError "missing destructor body")
    expect (fn.nonThrowing == spec) s!"wrong destructor exception specification on {name}"
  let some f := p.funcs.find? (·.name == "default.A") | throw (IO.userError "missing default ctor")
  expect f.nonThrowing "lost defaulted constructor noexcept specification"

private def unionPlans : IO Unit := do
  let p ← IO.ofExcept (← read ("union U{int x;int y;};int main(){" ++
    "U a; U b{}; U c{.y=5}; a.x=c.y; return a.x;}"))
  let [.seq [.unionDecl _ a _ none], .seq [.unionDecl _ _ [x, y] (some (first, .lit _ 0))],
       .seq [.unionDecl _ c _ (some (designated, .lit _ 5))],
       .unionAssign _ dst f (.unionRead _ src g), .ret (some (.unionRead i owner id))] ← body p
    | throw (IO.userError "missing union initialization or direct member access")
  expect (p.records.isEmpty && x.id != y.id && x.id == first && y.id == designated &&
    f == x.id && g == y.id && a.id == dst && c.id == src && owner == a.id && id == f &&
    i.ty == .int && i.cat == .prvalue) "lost union field, owner or load"
  let q ← IO.ofExcept (← read ("struct B{int n;~B(){}};union U{int x;int y;};" ++
    "int main(){U u{B{40}.n};u.y=B{2}.n+u.x;return u.y;}"))
  let [.seq [.unionDecl _ _ _ (some (_, .cleanup ..))], .unionAssign _ _ _ (.cleanup ..), _] ← body q
    | throw (IO.userError "union full-expression cleanup boundary")

private def unionCases : List (String × Int) := [
  ("union U{int x;unsigned y;};int main(){U u{};return u.x;}", 0),
  ("union U{int x;int y;};int main(){U u{.y={}};return u.y;}", 0),
  ("union U{int x;int y;};int main(){union U a;a.y=42;return ((a.y));}", 42),
  ("union U{int x;int y;};int main(){U u{40};u.y=u.x+1;u.x=u.y+1;return u.x;}", 42),
  ("union U{int x;unsigned y;};int main(){U u{42},v{};v.y=u.x;return v.y;}", 42),
  ("union U{int x;int y;};int main(){U u{42};{U u{};u.y=1;}return u.x;}", 42),
  ("union U{int x;int y;};int fail(){throw 2;}" ++
    "int main(){U u{40};try{u.y=fail();}catch(int n){return u.x+n;}return 0;}", 42),
  ("struct B{int n;~B(){}};union U{int x;int y;};" ++
    "int main(){U u{B{40}.n};u.y=B{2}.n+u.x;return u.y;}", 42)]

private def objects : IO Unit := do
  for (src, expected) in pointerQualifierCases ++ objectCases ++ extendedCases ++ baseCases ++
      languageCases ++ memberArrayCases ++ zeroCases ++ matrixCases ++ standaloneCases ++ localCases ++ unionCases do
    let out ← probe src
    let .normal n := out | throw (IO.userError s!"object probe: {repr out} in {src}")
    expect (n == expected) s!"object probe yielded {n}, expected {expected} in {src}"
  let out ← probe "struct A{int x=4;};int main(){A* a=new A;int* p=&a->x;delete a;return *p;}"
  let .fault (.ub msg) := out | throw (IO.userError s!"expired field: {repr out}")
  expect (msg.contains "outside its lifetime") msg
  for src in beforeLifetimeCases do
    let out ← probe src
    let .fault (.ub msg) := out | throw (IO.userError s!"expected premature access: {repr out} in {src}")
    expect (msg.contains "outside its lifetime") msg
  for src in indeterminateCases do
    let out ← probe src
    let .fault (.ub msg) := out | throw (IO.userError s!"expected indeterminate read: {repr out} in {src}")
    expect (msg.contains "indeterminate") msg

private def failures := [
  (classInput deletedDefault "X x(1);::new (&x) X();", "Clang rejected input"),
  (classInput deletedCopy "X x(1),y(2);::new (&x) X(y);", "Clang rejected input"),
  (deletedDestructor ++ "void f(X& x){x.~X();}int main(){}", "Clang rejected input"),
  (classInput "struct D{int a[2];};struct M{D d;};struct X{M m;};"
    "X x;::new (&x) X();", "requires scalar fields"),
  (classInput "struct D{const int n=0;};struct X{D d;};"
    "X x;::new (&x) X();", "requires unqualified fields"),
  (classInput "struct D{};struct X{const D d;X():d(){}};"
    "X x;::new (&x) X();", "requires unqualified fields"),
  ("using I=const int;struct D{I n;};struct X{D d;};int main(){X x{{1}};x.~X();}",
    "requires unqualified fields"),
  ("struct D{volatile int n;};struct X{D d;};int main(){X x;x.~X();}", "volatile"),
  (classInput "struct B{};struct D:B{};struct X{D d;};" "X x;::new (&x) X();",
    "no bases or virtual functions"),
  (classInput "struct D{virtual ~D(){}};struct X{D d;};" "X x;::new (&x) X();",
    "no bases or virtual functions"),
  (classInput "struct D{[[no_unique_address]] int n;};struct X{D d;};" "X x;::new (&x) X();",
    "NoUniqueAddressAttr"),
  (classInput "struct D{};struct X{[[no_unique_address]] D d;};" "X x;::new (&x) X();",
    "NoUniqueAddressAttr"),
  ("union U{int n;};struct D{U u;};struct X{D d;};int main(){X x;x.~X();}", "unsupported type 'U'"),
  (classInput "struct A{};struct D{A& a;};struct X{D d;};"
    "A a;X x{{a}};x.~X();", "requires scalar fields"),
  (classInput nestedEntry "int n=0;X x(&n,2);D& r=x.d;::new (&r) D(&n,40);",
    "direct mutable automatic local"),
  ("#include <new>\nint main(){\n/* // */ #define N int\nN n=42;return n;}",
    "directives in standard-header input"),
  ("#include <new>\nint main(){\n/* // */ %:define N int\nN n=42;return n;}",
    "directives in standard-header input"),
  ("#include <new>\nstruct C{}; int n=1; int main(){}", "expected a class definition or main"),
  ("#include <new>\nstruct C{}; void f(){} int main(){}", "expected a class definition or main"),
  ("#include <new>\nstruct C{\n#define N int\nN n;};int main(){}", "directives in standard-header input"),
  ("#include <new>\nstruct C{\n/* // */ #define N int\nN n;};int main(){}",
    "directives in standard-header input"),
  (classInput classValue "X x(0);new (&x) X(42);", "global ::new"),
  (classInput classValue "X x(0);::new (&x) const X(42);", "global ::new"),
  (classInput classValue "X x(0);X* p=&x;::new (p) X(42);", "address of a direct same-class"),
  (classInput classValue "X x(0);X* p=&x;X& r=*p;::new (&r) X(42);", "direct mutable automatic local"),
  (classInput classValue "X x(0);X& r=static_cast<X&>(x);::new (&r) X(42);", "direct mutable automatic local"),
  (classInput classValue "X x(0),ys[1]{X(1)};X& r=true?x:ys[0];::new (&r) X(42);",
    "direct mutable automatic local"),
  (classInput classValue "X x(0),y(1);::new (&(true?x:y)) X(42);", "direct mutable automatic local"),
  (classInput classValue "X&& t=X(0);X& r=t;::new (&r) X(42);", "direct mutable automatic local"),
  (classInput (classValue ++ "struct Holder{X x;};")
    "Holder h{X(0)};X& a=h.x,&b=a;::new (&b) X(42);", "direct mutable automatic local"),
  (classInput "struct X{};struct Y:X{};" "Y y;X& r=y;::new (&r) X();", "direct mutable automatic local"),
  (classInput (classValue ++ "struct Y{int n;};") "Y y{0};Y& r=y;::new (&r) X(42);",
    "address of a direct same-class"),
  (classInput classValue "X xs[1]{X(0)};::new (&xs[0]) X(42);", "direct mutable automatic local"),
  (classInput (classValue ++ "struct Y{int n;};") "Y y{2};::new (&y) X(42);",
    "address of a direct same-class"),
  (classInput "struct X{int n;};" "X x{0};::new (&x) X{42};", "direct complete class constructor"),
  (classInput "struct X{int a[2];};" "X x;::new (&x) X();", "requires scalar fields"),
  (classInput "struct X{const int n;X(int a):n(a){}};" "X x(0);::new (&x) X(42);",
    "requires unqualified fields"),
  (classInput "struct A{};struct X{A& a;X(A& q):a(q){}};" "A a;X x(a);::new (&x) X(a);",
    "requires scalar fields"),
  (classInput "struct A{};struct X:A{};" "X x;::new (&x) X();", "no bases or virtual functions"),
  (classInput "struct X{virtual ~X(){}};" "X x;::new (&x) X();", "no bases or virtual functions"),
  (classInput classValue "X x(0);return x.n+(x.~X(),1);", "unsequenced"),
  ("struct X{};int main(){X x;X* p=&x;p->~X();}", "direct class destructor"),
  ("struct X{};int main(){const X x{};x.~X();}", "direct mutable automatic local"),
  ("struct X{};int main(){X x;const X& r=x;r.~X();}", "direct mutable automatic local"),
  ("struct X{};int main(){const X x{};const X& r=x;r.~X();}", "direct mutable automatic local"),
  ("struct X{};int main(){X x[1]{};X& r=x[0];r.~X();}", "direct mutable automatic local"),
  ("struct X{};int main(){try{throw X{};}catch(X& x){X& r=x;r.~X();}}", "direct mutable automatic local"),
  ("struct X{};X& id(X& x){return x;}int main(){X x;X& r=id(x);r.~X();}", "direct mutable automatic local"),
  ("struct X{};void f(){X x;x.~X();}int main(){}", "direct mutable automatic local"),
  ("struct D{int n;};struct E{int n;const D& d=D{n};};int main(){E e(42);}",
    "unsupported extension of temporary lifetime"),
  (resultHolder ++ "int main(){int n=42;R x=(0,R{D{&n}});return n;}",
    "ambiguous lifetime extension of aggregate result"),
  ("union U{int x=1;};int main(){}", "union requires named int"),
  ("union U{int x:3;};int main(){}", "union requires named int"),
  ("union U{int x[2];};int main(){}", "union requires named int"),
  ("union U{long x;};int main(){}", "union requires named int"),
  ("union U{volatile int x;};int main(){}", "union requires named int"),
  ("union U{int x;~U(){}};int main(){}", "union requires named int"),
  ("union U{int x;};int main(){U u{42};U v=u;}", "union requires default or single-field"),
  ("union U{int x;};int main(){U u{42};U& v=u;}", "unsupported type 'U'"),
  ("union U{int x;};struct S{U u;};int main(){}", "unsupported type 'U'"),
  ("union U{int x;};int main(){U a[2]{};}", "unsupported type 'U'"),
  ("union U{int x;};int main(){U u{42};return (&u)->x;}", "direct automatic union local"),
  ("union U{int x;};int main(){U u{42};int* p=&u.x;}", "direct read or discarded assignment"),
  ("union U{int x;};int main(){U u{42};int& r=u.x;}", "direct read or discarded assignment"),
  ("union U{int x;};int main(){U u{42};++u.x;}", "direct read or discarded assignment"),
  ("union U{int x;};int main(){U u{42};u.x+=1;}", "direct read or discarded assignment"),
  ("union U{int x;};int main(){U u{};return u.x=42;}", "direct read or discarded assignment"),
  ("union U{int x;unsigned y;};int main(){U u{42};u.y=u.x;}", "possible overlapping assignment"),
  ("union U{int x;unsigned y;};int main(){U u{42};u.x=u.x;}", "possible overlapping assignment"),
  ("struct E{int n;};int main(){E e{7};try{\nthrow e;}catch(...){}}",
    ":2:7: expected a directly constructed exception prvalue"),
  ("struct E{int n;};int main(){E e{1};try{throw static_cast<E&&>(e);}catch(...){}}",
    "directly constructed exception prvalue"),
  ("struct E{int n;};int main(){E e{1};try{throw E{e};}catch(...){}}",
    "directly constructed exception prvalue"),
  ("struct E{int n;};int main(){try{throw E{1};}catch(E& e){throw e;}}",
    "directly constructed exception prvalue"),
  -- A prvalue can pass Clang's checks without satisfying the hypothetical
  -- lvalue copy required by N4861 [except.throw]/5. Use catch-all here so
  -- the throw itself must establish eligibility.
  ("struct E{E(int){}E(const E&)=delete;};int main(){try{throw E(42);}catch(...){}}",
    "simple implicit trivial copy"),
  ("struct E{E(int){}private:E(const E&)=default;};int main(){try{throw E(42);}catch(...){}}",
    "simple implicit trivial copy"),
  ("struct E{E(int){}E(E&&)=default;};int main(){try{throw E(42);}catch(...){}}",
    "simple implicit trivial copy"),
  ("struct E{E(int){}explicit E(const E&)=default;};int main(){try{throw E(42);}catch(...){}}",
    "simple implicit trivial copy"),
  ("struct B{int n;};struct E:B{};int main(){try{throw E{{42}};}catch(B& e){return e.n;}}",
    "base-free exception class"),
  ("struct B{};struct E:virtual B{};int main(){try{throw E();}catch(...){}}",
    "base-free exception class"),
  ("struct E{int& n;};int main(){int x=42;try{throw E{x};}catch(...){}}",
    "scalar or pointer fields"),
  ("struct E{int a[2];};int main(){try{throw E{{1,2}};}catch(...){}}",
    "scalar or pointer fields"),
  ("struct F{int n;};struct E{F f;};int main(){try{throw E{{42}};}catch(...){}}",
    "scalar or pointer fields"),
  ("struct E{int n;};int main(){try{throw E{1};}catch(E e){return e.n;}}",
    "exact class lvalue reference handler"),
  ("struct B{};struct E:B{};int main(){try{throw 1;}catch(E&){}catch(...){}}",
    "base-free exception class"),
  (placed "int x=3;new (&x) int(42);", "global ::new"),
  (placed "int* p=::new (std::nothrow) int(42);", "global ::new"),
  (placed "int x=3;::new (&x) const int(42);", "global ::new"),
  (placed "int x=3;::new (&x) int[1]{42};", "global ::new"),
  (placed "int x=3;new (&x) int;", "global ::new"),
  (placed "int x=3;::new (&x) int[1];", "global ::new"),
  (placed "int x=3;::new (&x) unsigned;", "global ::new"),
  (placed "int x=3;int* p=&x;::new (p) int;", "address of a direct int"),
  (placed "int x[1]{};int& r=x[0];::new (&r) int;", "direct mutable automatic int"),
  (placed "int x[1]{};::new (&x[0]) int;", "direct mutable automatic int"),
  (placed "int x=3;return x+(::new (&x) int,1);", "unsequenced"),
  (placed "int x=3;int n=1;::new (&x) int(++n+n);", "unsequenced"),
  (placed "int x=3;(void)sizeof(::new (&x) int(++x));", "UnaryExprOrTypeTraitExpr"),
  (placed "int x=3;(void)noexcept(::new (&x) int(++x));", "CXXNoexceptExpr"),
  (placed "int x=3;int* p=&x;::new (p) int(42);", "address of a direct int"),
  (placed "int x=3;::new ((++x,&x)) int(42);", "address of a direct int"),
  (placed "int x=3;int* p=&x;int& r=*p;::new (&r) int(42);", "direct mutable automatic int"),
  (placed "int x=3;int& r=static_cast<int&>(x);::new (&r) int(42);", "direct mutable automatic int"),
  (placed "int x=3,y[1]{};int& r=true?x:y[0];::new (&r) int(42);", "direct mutable automatic int"),
  (placed "int x=3;int& r=x;return x+*::new (&r) int(42);", "unsequenced"),
  (placed "int x[1]{};::new (&x[0]) int(42);", "direct mutable automatic int"),
  (placed "const int x=3;::new (const_cast<int*>(&x)) int(42);", "address of a direct int"),
  (placed "static int x=3;::new (&x) int(42);", "non-automatic local"),
  (placed "thread_local int x=3;::new (&x) int(42);", "non-automatic local"),
  (placed "int x=3;return x+(::new (&x) int(42),1);", "unsequenced"),
  (placed "int x=3;int* p=&x;return *p+*(::new (&x) int(42));", "unsequenced"),
  (placed "int x=3;return ::new (&x) int(41)==::new (&x) int(42);", "unsequenced"),
  ("int main(){using I=int;int x=3;return (x.~I(),1)+x;}", "unsequenced"),
  ("int main(){using I=int;int x=3;int* p=&x;p->~I();}", "direct mutable automatic int"),
  ("int main(){using I=int;int x=3;const int& r=x;r.~I();}", "direct mutable automatic int"),
  ("int main(){using I=int;try{throw 1;}catch(int x){int& r=x;r.~I();}}", "direct mutable automatic int"),
  ("int main(){using I=int;I x=3;x.~I();}", "direct mutable automatic int"),
  ("int main(){using I=int;const int x=3;x.~I();}", "direct mutable automatic int"),
  ("int main(){using I=int;constexpr int x=3;x.~I();}", "direct mutable automatic int"),
  ("int main(){using I=int;try{throw 1;}catch(int x){x.~I();}}", "direct mutable automatic int"),
  ("void f(int x){using I=int;x.~I();}int main(){}", "direct mutable automatic int"),
  ("void f(){using I=int;int x=3;x.~I();}int main(){}", "direct mutable automatic int"),
  ("#include <new>\nint x=3;int main(){::new (&x) int(42);}", "expected only <array>"),
  ("#include <new>\nvoid f(){} int main(){int x=1;::new (&x) int(42);}", "expected only <array>"),
  ("struct R{int x;R():x(42){}};int main(){R r{R()};return r.x;}", "CWG 2311"),
  ("struct B{int n;};struct D:B{};int main(){const D d{{1}};((B*)&d)->n=2;return d.n;}",
    "base conversion discards const"),
  ("int main(){const int x=1;const int* const p=&x;const int* const& r=p;return *(int*)r;}",
    "C-style cast of const object"),
  ("int main(){const int x=1;const int* const p=&x;return reinterpret_cast<long>(p);}",
    "integer token for pointer to const"),
  ("int main(){int x=1;int* const p=&x;int* const& r=p;return reinterpret_cast<long>(&r);}",
    "integer token for pointer to const"),
  ("int main(){int n=1;int* volatile p=&n;return *p;}", "unsupported type"),
  ("int main(){int n=1;volatile int* const p=&n;return *p;}", "unsupported type"),
  (arrayHeader ++ "int global=9; int main(){return 0;}", "expected only <array>"),
  (arrayHeader ++ "int main(){return 0;} int global=9;", "extra declarations"),
  (arrayHeader ++ "int main(){std::array<unsigned int,2> a{};return a[0];}", "unsupported type"),
  (arrayHeader ++ "int main(){std::array<int,2> a{};return a.at(0);}", "unresolved member function"),
  (arrayHeader ++ "int main(){std::array<int,2> a{};for(double x:a){}return 0;}", "range variable"),
  (publication.replace "[&]{data=42" "[&flag,data]()mutable{data=42", "captured by reference"),
  (publication.replace "data=42;" "data=42;++data;", "payload assignment followed by store"),
  (publication.replace "memory_order_acquire" "memory_order_seq_cst", "expected memory_order_acquire"),
  (publication.replace "writer.join();reader.join();" "reader.join();writer.join();", "unexpected receiver"),
  (publication.replace "return result+data;" "return flag.load();", "outside the publication region"),
  ("int main(){\n  long double x=0; return 0;}", ":2:15: unsupported type 'long double'"),
  ("int main(){return __builtin_bit_cast(int,1.0f);}", "bit cast requires equal-width"),
  ("int main(){float x=1;double y=2;x+=y;return x;}", "promoted left operand"),
  ("int main(){\n#pragma clang fp contract(fast)\nfloat x=1;return x;}", "nondefault floating-point options"),
  ("struct A{int x;};int main(){constexpr A a{1};return a.x;}", "constexpr local requires a numeric scalar"),
  ("consteval int f(){return 1;} int main(){return f();}", "consteval function"),
  ("constexpr int f(){return __builtin_is_constant_evaluated()?1:2;}" ++
    "int main(){const int x=f();return *&x;}", "ambiguous trial constant evaluation"),
  ("template<class...T>int f(T...){return 1;} int main(){return f(2);}", "template parameter pack"),
  ("int main(){int& x=x;return x;}", "self-reference"),
  ("int main(){int x=0;return x++ + x;}", "unsequenced"),
  ("int main(){int x=0;return (x=1)+(x=2);}", "potentially conflicting unsequenced accesses"),
  ("int id(int x){return x;}int main(){int x=0;return id(++x)+id(x);}",
    "potentially conflicting unsequenced accesses"),
  ("int main(){static int x=0;return x;}", "non-automatic"),
  ("int f(); int main(){return f();}", "no definition"),
  ("struct B{virtual B* f(){return this;}};struct D:B{D* f(){return this;}};int main(){}",
    "covariant virtual return"),
  ("struct B{};struct D:B{};D* f(B* b){return static_cast<D*>(b);}int main(){}", "BaseToDerived"),
  ("#define F(x) x.f()\nstruct B{virtual int f(){return 1;}};int g(B& b){return F(b);}int main(){}",
    "macro in virtual call"),
  ("struct A{int x;}; int f(A a){return a.x;} int main(){}", "record parameter by value"),
  ("int main(){int (&a)[2]=a;return 0;}", "self-reference in local initializer"),
  ("int main(){constexpr int a[2]{42,a[0]};return a[1];}", "self-reference"),
  ("int main(){static int a[2]{42,a[0]};return a[1];}", "non-automatic local"),
  (arrayHeader ++ "int main(){std::array<int,2> a{42,a[0]};return a[1];}", "self-reference"),
  ("int main(){using A=int[][3];return 0;}", "unsupported type 'int[][3]'"),
  ("struct M{int a[2][3];};int main(){M m{};const int(*p)[3]=m.a;return reinterpret_cast<long>(p);}",
    "integer token for pointer to const"),
  ("struct L{L()=delete;};struct O{L a;O()=default;};int main(){O o{};}", "Clang rejected input"),
  ("int main(){try{throw 1u;}catch(...){}}", "only int exceptions"),
  ("int main(){try{throw 1;}catch(long){}}", "int& catch parameter"),
  ("void f()noexcept(1+1==2){} int main(){}", "computed exception specification"),
  ("int main()try{return 0;}catch(...){return 1;}", "unsupported function body"),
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
  orderConversions
  orderFaults
  lifetime
  extensionPlans
  parenPlans
  resultPlans
  selectionPlans
  recordMethods
  rollbackHistories
  inheritance
  arrayFields
  memberArrayCopy
  matrixPlans
  standalonePlans
  newArrayPlans
  localPlans
  dmiPlans
  destinationPlans
  zeroPlans
  specialization
  floating
  placementPlans
  referencePlacementPlan
  classPlacementPlans
  classReferencePlan
  nestedClassPlans
  bodylessDestructor
  deletedSpecialPlans
  standardHeaders
  aggregateException
  constructedException
  exceptionSpecs
  unionPlans
  temporaryBoundaries
  objects
  for (src, msg) in failures do
    let .error err ← read src | throw (IO.userError s!"unexpected acceptance of {src}")
    expect (err.contains msg && err.contains "input unit.cpp:") s!"expected {msg}, got {err}"
  let n := pointerQualifierCases.length + objectCases.length + extendedCases.length +
    baseCases.length + memberArrayCases.length + zeroCases.length + matrixCases.length +
    standaloneCases.length + localCases.length + indeterminateCases.length + beforeLifetimeCases.length + unionCases.length + 1
  IO.println s!"frontend: 46 translation checks, 1 low-fuel check, 9 lifetime executions, 4 rollback histories, {n} object and exception executions, {languageCases.length} template, constant and floating executions, 4 library executions, {failures.length} rejection checks passed"

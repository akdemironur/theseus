import Theseus.Frontend.Project

/-! Run with `lake env lean --run tests/terminal/Selection.lean` after
    building Theseus.Frontend.Project. No installed test files are needed. -/
open Lean System Theseus.Frontend
open Theseus.Terminal.Database (selectEntry evidence)

private def ensure (ok : Bool) (what : String) : IO Unit := do
  unless ok do throw <| IO.userError what

private def checkIdentities : IO Unit := do
  let render := fun (id : String) => Import.renderProject {
    funcs := [{name := "_Z2f0x", params := [⟨id, .long, false⟩], result := .long,
               body := .ret (some (.var ⟨.long, .lvalue, "0x123"⟩ id))}] }
  let short ← IO.ofExcept (render "0x123")
  let long ← IO.ofExcept (render "0x123456789abcdef0")
  ensure (short == long && short.contains "atLoc := \"0x123\"" &&
    (short.splitOn "\"d0\"").length == 3) "identity depends on pointer width or location"
  for broken in ["d0", "0x", "0xyz", "name0x1"] do
    let .error _ := render broken | throw (IO.userError s!"accepted declaration ID {broken}")

private def expect (entry : Json) (query status : String) : IO Json := do
  try
    discard <| Project.select entry (some query)
  catch e =>
    let j ← IO.ofExcept <| Json.parse e.toString
    ensure (str j "status" == status) s!"{query}: {e}"
    return j
  throw <| IO.userError s!"Unexpected success for {query}"

private def header := "#pragma once
namespace lib {
int choose(bool x) { return x ? 1 : 2; }
int choose(int x) { return x + 3; }
int bad(int x) { switch (x) { case 1: return 6; default: return 7; } }
int via(int x) { return bad(x); }
struct Data {
    int inner;
    int value() const { return inner; }
    int extra() const { return bad(inner); }
};
template<class T> struct M {
    static bool positive(T x) { return 0 < x; }
};
}
"

private def unit := "#include <lib.hpp>
int runner(int x) { return lib::choose(x); }
bool check(int x) { return lib::M<int>::positive(x); }
bool effect(lib::M<int>& m, int x) { return (++x, m).positive(x); }
int read(const lib::Data& d) { return d.value(); }
int take(int, int);
int unresolved(int x) { return take(x,x); }
int global = 1;
int hidden() { return global; }
"

private def checkEnums (dir : FilePath) (entry : Json) : IO Unit := do
  -- The two R declarations share a source location. Only their instantiated
  -- declaration IDs distinguish the indices. The unused sibling is implicit.
  IO.FS.writeFile (dir / "unit.cpp") "template<int N> struct Order {
    enum Channel { R = N * 2, unused };
};
int difference(const int* p) { return p[Order<0>::R] - p[Order<1>::R]; }
int signedIndex() { return Order<1>::R; }
unsigned unsignedIndex() { return Order<2>::R; }
struct Other {
    enum class Scoped { S = 1 };
    enum Fixed : unsigned { F = 1 };
    enum Wide { W = 2147483648u };
    enum Negative { M = -1 };
};
int implicitIndex(const int* p) { return p[Order<0>::unused]; }
int scoped() { return static_cast<int>(Other::Scoped::S); }
unsigned fixed() { return Other::F; }
unsigned wide() { return Other::W; }
int negative() { return Other::M; }
int runtime(const int* p) { Order<1>::Channel c = Order<1>::R; return p[c]; }
"
  let (report, fn) ← Project.selectFunction entry "difference"
  let points ← IO.ofExcept (field report "occurrences").getArr?
  let evidence := points.filterMap fun p => (field (field p "enumerator") "value").getNat?.toOption
  ensure (evidence == #[0, 2]) "missing enumerator values in the source receipt"
  let .block [.ret (some (.binary _ "-" lhs rhs))] := fn.body
    | throw (IO.userError "missing indexed subtraction")
  for (arg, expected) in [(lhs, (0 : Int)), (rhs, 2)] do
    let .cast _ "LValueToRValue" (.binary _ "[]" _ (.lit _ n)) := arg
      | throw (IO.userError "expected a literal channel index")
    ensure (n == expected) "confused enumerators across specializations"
  let (_, signed) ← Project.selectFunction entry "signedIndex"
  let .block [.ret (some (.lit i 2))] := signed.body
    | throw (IO.userError "missing signed enumerator")
  ensure (i.ty == .int) "wrong signed enumerator type"
  let (_, unsigned) ← Project.selectFunction entry "unsignedIndex"
  let .block [.ret (some (.cast u "IntegralCast" (.lit v 4)))] := unsigned.body
    | throw (IO.userError "lost unsigned enumerator conversion")
  ensure (u.ty == .uint && v.ty == .int) "wrong unsigned enumerator type"
  for name in ["implicitIndex", "scoped", "fixed", "wide", "negative", "runtime"] do
    discard <| expect entry name "unsupported"

def main : IO Unit := IO.FS.withTempDir fun dir => do
  checkIdentities
  IO.FS.createDirAll (dir / "my headers")
  IO.FS.writeFile (dir / "my headers/lib.hpp") header
  IO.FS.writeFile (dir / "unit.cpp") unit
  let db := dir / "compile_commands.json"
  IO.FS.writeFile db (toJson [Json.mkObj [
    ("directory", .str dir.toString), ("file", .str "unit.cpp"),
    ("arguments", toJson ["clang++-22", "-std=c++20", "-I./my headers", "-c", "./unit.cpp"])]]).compress
  let entry ← selectEntry (some db.toString) none none none
  let start ← evidence entry
  let ambiguous ← expect entry "choose" "ambiguous"
  ensure ((← IO.ofExcept (field ambiguous "candidates").getArr?).size == 2) "overload count"
  let known ← Project.select entry (some "lib::choose(int)")
  ensure (str known "signature" == "lib::choose(int)") "overload selection"
  let caller ← Project.select entry (some "runner")
  let included ← IO.ofExcept (field caller "included").getArr?
  ensure (included.size == 2) "callee closure"
  let points ← IO.ofExcept (field caller "occurrences").getArr?
  for d in included, i in [:included.size] do
    ensure (points.any fun p =>
      str p "path" == toString i && str p "file" == str d "file" &&
      str p "key" == str d "key" && str p "signature" == str d "signature") "lost body origin"
  ensure (points.any fun p => (str p "path").startsWith "1." &&
    str p "expression" == "x + 3" && field p "line" == toJson 4 &&
    str p "signature" == "lib::choose(int)") "wrong callee expression"
  ensure (!(str caller "source").contains "bad") "irrelevant body included"
  let read ← Project.select entry (some "read")
  ensure ((str read "source").contains "field:lib::Data/inner") "missing field"
  ensure (!(str read "source").contains "extra") "unused method included"
  let selected ← Project.select entry (some "lib::M<int>::positive(int)")
  ensure (flag selected "static" && (field selected "receiver").isNull) "invented receiver"
  ensure ((str selected "file").endsWith "/my headers/lib.hpp") "wrong header"
  let qualified ← Project.select entry (some "check")
  ensure ((← IO.ofExcept (field qualified "included").getArr?).size == 2) "lost static call"
  let effect ← expect entry "effect" "unsupported"
  ensure ((str effect "message").contains "unsupported callee") "lost evaluated object expression"
  let missing ← expect entry "lib::M<long>::positive(long)" "missing_input"
  ensure ((str missing "message").contains "instantiate") "missing guidance"
  let undefined ← expect entry "unresolved" "unsupported"
  ensure ((str undefined "message").contains "take(int, int)") "missing callee signature"
  let hidden ← expect entry "hidden" "unsupported"
  let chain ← IO.ofExcept (field hidden "chain").getArr?
  ensure (chain.size == 2 && str chain[1]! "use" == "global") "missing external use site"
  -- Both the mangling of f0(long long) and the stable field key contain
  -- "0x". The type spelling d0 also coincides with the first normalized ID.
  IO.FS.writeFile (dir / "unit.cpp") "struct d0 { long long member0x42; };
long long f0(long long x) { return x; }
long long f1(long long y) { return f0(y); }
long long select0x42(d0& box) { return f1(box.member0x42); }
"
  let symbols ← Project.select entry (some "select0x42")
  let printed := str symbols "source"
  for symbol in ["_Z2f0x", "_Z2f1x", "field:d0/member0x42", "Theseus.Ty.record \"d0\""] do
    ensure (printed.contains symbol) s!"renamed source symbol {symbol}"
  ensure (printed == str (← Project.select entry (some "select0x42")) "source")
    "unstable declaration numbering"
  IO.FS.writeFile (dir / "unit.cpp") (unit.replace "return lib::choose(x)" "return lib::via(x)")
  ensure ((← evidence entry) != start) "changed source not detected"
  let unsupported ← expect entry "runner" "unsupported"
  ensure ((str unsupported "message").contains "SwitchStmt") "expected switch diagnostic"
  let path ← IO.ofExcept (field unsupported "chain").getArr?
  ensure (path.size == 5 && str path[4]! "declaration" == "lib::bad") "lost transitive chain"
  -- Clang omits the repeated .ipp filename on the second sibling.
  IO.FS.writeFile (dir / "my headers/lib.hpp")
    "template<class T> struct A { static int a(); static int b(); };\n#include \"defs.ipp\"\n"
  IO.FS.writeFile (dir / "my headers/defs.ipp")
    "template<class T>\nint A<T>::a() { return 42; }\n\ntemplate<class T>\nint A<T>::b() { return 43; }\n"
  IO.FS.writeFile (dir / "unit.cpp")
    "#include <lib.hpp>\nint main() { return A<int>::a() + A<int>::b(); }\n"
  let second ← Project.select entry (some "A<int>::b()")
  ensure ((str second "file").endsWith "/defs.ipp" && field second "line" == toJson 5 &&
    (str second "source").contains "defs.ipp:5:") "elided origin"
  IO.FS.writeFile (dir / "unit.cpp") "void operator delete(void*) noexcept {}\nvoid freeInt(int *p){delete p;}\n"
  let replaced ← expect entry "freeInt" "unsupported"
  ensure ((str replaced "message").contains "deallocation") "ignored replacement operator"
  IO.FS.writeFile (dir / "unit.cpp")
    "struct B { friend void operator delete(void*) noexcept {} };\nvoid freeInt(int *p){delete p;}\n"
  let friendOp ← expect entry "freeInt" "unsupported"
  ensure ((str friendOp "message").contains "deallocation") "ignored friend replacement operator"
  IO.FS.writeFile (dir / "unit.cpp") "int f() { return 1; } int counter = f(); int main() { return 0; }\n"
  discard <| expect entry "main" "unsupported"
  IO.FS.writeFile (dir / "unit.cpp")
    "int counter = 1; namespace detail { int main() { return 0; } }\n"
  discard <| Project.select entry (some "detail::main")
  for startup in ["struct S { inline static int x = f(); };",
      "__attribute__((constructor)) void early() { throw 13; }",
      "__attribute__((destructor)) void late() { throw 13; }"] do
    IO.FS.writeFile (dir / "unit.cpp")
      ("int f() { return 1; }\n" ++ startup ++ "\nint main() { return 0; }\n")
    let failed ← expect entry "main" "unsupported"
    ensure ((str failed "message").contains "startup or teardown") "ignored global effect"
  -- The only field access is on left::T. Projection must not use the left
  -- record to interpret the unrelated short spelling of right::T.
  IO.FS.writeFile (dir / "unit.cpp") "namespace left { struct T { int a; }; }
namespace right { struct T { bool b; };
  int mix(const T& x, const left::T& y) { return y.a; }
  int qualified(const right::T& x, const left::T& y) { return y.a; }
}
"
  let ambiguousType ← expect entry "right::mix" "unsupported"
  ensure ((str ambiguousType "message").contains "Ambiguous record type") "conflated namespace types"
  let both ← Project.select entry (some "right::qualified")
  ensure (field both "layouts" == toJson ["left::T","right::T"]) "unused parameter type dropped"
  IO.FS.writeFile (dir / "unit.cpp") "namespace example { int f(int); }
int example::f(int x) { return x; }
struct Box { static int get(int); int read(int) const; };
int Box::get(int x) { return example::f(x); }
int Box::read(int x) const { return x; }
struct CompileOnly { consteval int read(int x) const { return x; } };
int va(int x,...) { return x; }
"
  let stat ← Project.select entry (some "Box::get(int)")
  ensure (flag stat "static" && (field stat "receiver").isNull &&
    str stat "owner" == "Box") "static redeclaration lost its owner"
  let deps ← IO.ofExcept (field stat "included").getArr?
  ensure (deps.size == 2 && str deps[1]! "signature" == "example::f(int)") "wrong semantic namespace"
  let separate ← expect entry "Box::read(int) const" "unsupported"
  ensure ((str separate "message").contains "inline member") "out-of-line member diagnostic"
  let immediate ← expect entry "CompileOnly::read(int) const" "unsupported"
  ensure ((str immediate "message").contains "consteval") "runtime call of immediate function"
  discard <| expect entry "va(int, ...)" "unsupported"
  IO.FS.writeFile (dir / "unit.cpp") "template<bool X> struct B { static int f() { return 1; } };
template<> struct B<true> { static int f() { return 2; } };
template<bool X> int g() { return 11; }
template<> int g<true>() { return 22; }
int main() { return B<true>::f() + B<false>::f() + g<true>() + g<false>(); }
"
  let yes ← Project.select entry (some "B<true>::f()")
  let no ← Project.select entry (some "B<false>::f()")
  ensure (str yes "key" != str no "key" && field yes "line" == toJson 2 &&
    field no "line" == toJson 1) "wrong boolean specialization"
  let checkFn ← Project.select entry (some "g<true>()")
  ensure (field checkFn "line" == toJson 4) "wrong explicit function specialization"
  -- Clang can leave value_type* spelled identically in several static methods.
  -- Each definition must use the aliases of its own instantiated class.
  IO.FS.writeFile (dir / "unit.cpp") "struct Color { typedef unsigned char value_type; };
struct Integer { typedef int value_type; };
struct Small { typedef short value_type; };
template<class ColorT> struct Compositor {
    typedef ColorT color_type;
    typedef typename color_type::value_type value_type;
    static void blend_pix(value_type* p) { p[0] = 0; }
    static void shadow(value_type* p) { using value_type = int; p[0] = 0; }
};
template<class T> struct Misleading {
    using uint8_t = T;
    static void write(uint8_t* p) { p[0] = 0; }
    static int ignore(uint8_t*) { return 7; }
};
void conflict(unsigned char* p, int* q, short* r) {
    Compositor<Color>::shadow(p);
    Misleading<int>::write(q);
    Misleading<short>::ignore(r);
    Misleading<unsigned char>::ignore(p);
}
void blend(unsigned char* p) { Compositor<Color>::blend_pix(p); }
void blend_both(unsigned char* p, int* q) {
    Compositor<Color>::blend_pix(p);
    Compositor<Integer>::blend_pix(q);
}
void blend_short(short* p) { Compositor<Small>::blend_pix(p); }
"
  let (blend, wrapper) ← Project.selectFunction entry "blend"
  ensure (wrapper.params.map (·.ty) == [.ptr .uchar] &&
    (← IO.ofExcept (field blend "included").getArr?).size == 2) "lost byte compositor call"
  let (mixed, _) ← Project.selectFunction entry "blend_both"
  let callees ← IO.ofExcept (field mixed "included").getArr?
  ensure (callees.size == 3) "merged static specializations"
  for (owner, ty) in [("Compositor<Color>", Theseus.Ty.uchar), ("Compositor<Integer>", .int)] do
    let some method := callees.find? (fun d => str d "owner" == owner)
      | throw (IO.userError s!"missing {owner} method")
    let (_, fn) ← Project.selectFunction entry (str method "signature")
    ensure (fn.params.map (·.ty) == [.ptr ty]) s!"wrong value_type in {owner}"
  discard <| expect entry "Compositor<Small>::blend_pix" "unsupported"
  let shadow ← expect entry "Compositor<Color>::shadow" "unsupported"
  ensure ((str shadow "message").contains "shadows a class alias") "missed local shadow"
  let collision ← expect entry "Misleading<int>::write" "unsupported"
  ensure ((str collision "message").contains "shadows a known type") "lost redefined uint8_t"
  let unsupported ← expect entry "Misleading<short>::ignore" "unsupported"
  ensure ((str unsupported "message").contains "shadows a known type") "mistook short for a byte"
  let (_, byte) ← Project.selectFunction entry "Misleading<unsigned char>::ignore"
  ensure (byte.params.map (·.ty) == [.ptr .uchar]) "lost a matching uint8_t alias"
  IO.FS.writeFile (dir / "unit.cpp") "template<unsigned X> int q() { return 1; }
template<auto X> int h() { return 2; }
int use() { return q<4294967295U>() + h<true>(); }
int id(unsigned int x) { return 1; }
"
  discard <| Project.select entry (some "q<4294967295>()")
  discard <| expect entry "q<-1>()" "missing_input"
  discard <| expect entry "h<-1>()" "missing_input"
  discard <| expect entry "h" "unsupported"
  discard <| expect entry "id(unsignedint)" "missing_input"
  IO.FS.writeFile (dir / "my headers/fragment.inc") "return 13;\n"
  IO.FS.writeFile (dir / "unit.cpp") "int split() {\n#include <fragment.inc>\n}\n"
  let split ← expect entry "split" "unsupported"
  ensure ((str split "message").contains "fragment.inc") "misattributed statement offsets"
  IO.FS.writeFile (dir / "my headers/open.hpp") "namespace ns {\n"
  IO.FS.writeFile (dir / "unit.cpp")
    "#include <open.hpp>\nint f() { return 11; }\n}\nint g() { return 12; }\n"
  let last ← Project.select entry (some "g()")
  ensure ((str last "file").endsWith "/unit.cpp" && field last "line" == toJson 4)
    "lost origin after a split namespace"
  checkEnums dir entry
  IO.println "Selection passed. Overload, instantiation, layout, exclusion and rejection controls checked."

// [class.mi] gives each non-virtual path a distinct root subobject, while
// virtual paths in the same complete object identify the same root.
// No test relies on an offset, vtable layout, or complete-object address.
pub const BASES: u8 = 12;

fn diamond(shared: bool, a: u8, k: u8, pointers: bool) -> (String, u8) {
    let edge = if shared { "virtual " } else { "" };
    let root = if shared {
        format!(", A({a})")
    } else {
        String::new()
    };
    let equal = if shared { "!=" } else { "==" };
    let paths = if pointers {
        "L* left = &obj; R* right = &obj; A* p = left; A* q = right;"
    } else {
        "L& left = obj; R& right = obj; A& x = left; A& y = right; A* p = &x; A* q = &y;"
    };
    let source = format!(
        "struct A {{ int v; A(int x) : v(x) {{}} }};
struct L : {edge}A {{ L() : A(11) {{}} }};
struct R : {edge}A {{ R() : A(23) {{}} }};
struct D : L, R {{ D() : R(), L(){root} {{}} }};
int main() {{
  D obj; {paths}
  if (p {equal} q) return 255;
  p->v += {k}; return p->v + q->v;
}}"
    );
    (source, if shared { 2 * (a + k) } else { 34 + k })
}

// Eight events at radix five leave the counter below 25,000,000.
fn event_log(initial: u8, digits: &[u32]) -> u8 {
    (digits.iter().fold(u32::from(initial), |n, d| 5 * n + d) % 251) as u8
}

fn ordered_bases(shared: bool, a: u8) -> (String, u8) {
    let classes = if shared {
        "struct A { int& x; A(int& n) : x(n) { x=5*x+1; } ~A() { x=5*x+1; } };
struct L : virtual A { L(int& n) : A(n) { x=5*x+2; } ~L() { x=5*x+2; } };
struct R : virtual A { R(int& n) : A(n) { x=5*x+3; } ~R() { x=5*x+3; } };
struct D : L, R {
  D(int& n) : R(n), L(n), A(n) { x=5*x+4; }
  ~D() { x=5*x+4; }
};"
    } else {
        "struct L { int& x; L(int& n) : x(n) { x=5*x+1; } ~L() { x=5*x+1; } };
struct R { int& y; R(int& n) : y(n) { y=5*y+2; } ~R() { y=5*y+2; } };
struct M { int& z; M(int& n) : z(n) { z=5*z+3; } ~M() { z=5*z+3; } };
struct D : L, R {
  M item;
  D(int& n) : item(n), R(n), L(n) { x=5*x+4; }
  ~D() { x=5*x+4; }
};"
    };
    let source = format!(
        "{classes}
int main() {{ int n = {a}; {{ D d(n); }} return n % 251; }}"
    );
    (source, event_log(a, &[1, 2, 3, 4, 4, 3, 2, 1]))
}

pub fn base(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    match kind {
        0 => (
            format!(
                "struct B {{ int x; B(int n) : x(n) {{}} }};
struct D : B {{ int y; D(int n) : B(n), y({k}) {{}} }};
int main() {{
  D d({a}); B& b = d; B* p = &d; if (&b != p) return 255;
  p->x += d.y; return b.x;
}}"
            ),
            a + k,
        ),
        1 => (
            format!(
                "struct B {{ int x = {a}; int bump() {{ return ++x; }} }};
struct D : B {{ int x = {k}; }};
int main() {{ D d; int n = d.bump(); B& b = d; return d.x + b.x + n; }}"
            ),
            2 * (a + 1) + k,
        ),
        2 => (
            format!(
                "struct L {{ int x = {a}; }}; struct R {{ int x = {k}; }};
struct D : L, R {{}};
int bump(R& r) {{ return ++r.x; }}
int main() {{
  D d; L& first = d; R* second = &d; int n = bump(d);
  if (&first.x == &second->x) return 255; return first.x + second->x + n;
}}"
            ),
            a + 2 * (k + 1),
        ),
        3 => (
            format!(
                "struct B {{ int x; }}; struct D : B {{}};
int main() {{ D* d = nullptr; B* b = d; if (b) return 255; return {a}; }}"
            ),
            a,
        ),
        4 | 5 => diamond(kind == 5, a, k, flag),
        6 => (
            format!(
                "struct A {{ int x = {a}; }};
struct L : virtual A {{}}; struct R : virtual A {{}}; struct D : L, R {{}};
int main() {{
  D d; D other; A* a = &d; A* b = &other; if (a == b) return 255;
  L& left = d; R& right = d; left.x += {k}; return right.x + other.x;
}}"
            ),
            2 * a + k,
        ),
        7 | 8 => ordered_bases(kind == 8, a),
        9 => (
            format!(
                "struct L {{ int& x; L(int& n) : x(n) {{ ++x; }} ~L() {{ x*=2; }} }};
struct R {{ int& y; R(int& n) : y(n) {{ y+={k}; throw 1; }} ~R() {{ y+=9; }} }};
struct D : L, R {{ D(int& n) : L(n), R(n) {{}} ~D() {{ x+=17; }} }};
int main() {{ int n = {a}; try {{ D d(n); }} catch (...) {{ return n; }} return 255; }}"
            ),
            2 * (a + 1 + k),
        ),
        10 => (
            format!(
                "struct A {{ int x = {a}; }};
struct B : A {{}}; struct C : B {{}}; struct Owner {{ C first; C second; }};
int main() {{
  Owner o; A& a = o.first; A& b = o.second; if (&a == &b) return 255;
  a.x += {k}; return o.first.x + o.second.x;
}}"
            ),
            2 * a + k,
        ),
        11 => {
            let init = if flag { "static_cast<D&&>(d)" } else { "d" };
            (
                format!(
                    "struct B {{
  int x;
  B(int n) : x(n) {{}}
  B(const B& b) : x(b.x+1) {{}}
  B(B&& b) : x(b.x+2) {{ b.x=0; }}
}};
struct D : B {{ int y; D(int n) : B(n), y({k}) {{}} }};
int main() {{ D d({a}); D t({init}); return d.x + t.x + t.y; }}"
                ),
                if flag { a + 2 + k } else { 2 * a + 1 + k },
            )
        }
        _ => unreachable!(),
    }
}

pub fn expired_bases() -> Vec<(String, &'static str)> {
    let types = "struct A { int x=2; ~A() {} }; struct L : virtual A {}; struct R : virtual A {}; struct D : L, R {};";
    [
        "A* p = nullptr; { D d; p = &d; } return p->x;",
        "D* p = new D; L& l = *p; A& a = l; delete p; return a.x;",
    ]
    .map(|body| {
        (
            format!("{types} int main() {{ {body} }}"),
            "object outside its lifetime",
        )
    })
    .into()
}

pub const DISPATCH: u8 = 12;

// [class.cdtor] applies equally to a direct call and one hidden behind
// an inherited, nonvirtual helper. The seven digits are three constructor
// bodies, one call via a base reference, then three destructor bodies.
fn phases(indirect: bool, a: u8) -> (String, u8) {
    let action = if indirect { "mark();" } else { "x=5*x+f();" };
    let source = format!(
        "struct A {{
  int& x;
  virtual int f() {{ return 1; }}
  void mark() {{ x=5*x+f(); }}
  A(int& n) : x(n) {{ {action} }}
  ~A() {{ {action} }}
}};
struct B : A {{
  int f() override {{ return 2; }}
  B(int& n) : A(n) {{ {action} }}
  ~B() {{ {action} }}
}};
struct D : B {{
  int f() override {{ return 3; }}
  D(int& n) : B(n) {{ {action} }}
  ~D() {{ {action} }}
}};
int main() {{
  int n = {a};
  {{ D d(n); A& b = d; n=5*n+b.f(); }}
  return n % 251;
}}"
    );
    (source, event_log(a, &[1, 2, 3, 3, 3, 2, 1]))
}

fn diamond_dispatch(kind: u8, a: u8, k: u8) -> (String, u8) {
    let edge = if kind == 8 { "" } else { "virtual " };
    let right = if kind == 7 {
        ""
    } else {
        "int f() override { return 3; }"
    };
    let derived = if kind == 6 {
        "int f() override { return 4; }"
    } else {
        ""
    };
    let source = format!(
        "struct A {{ virtual int f() {{ return 1; }} }};
struct L : {edge}A {{ int f() override {{ return 2; }} }};
struct R : {edge}A {{ {right} }};
struct D : L, R {{ {derived} }};
int main() {{
  D d; L& l = d; R& r = d; A& x = l; A& y = r;
  return {a} + {k} + 10*x.f() + y.f();
}}"
    );
    let pair = match kind {
        6 => 44, // Both paths dispatch to the most-derived override.
        7 => 22, // Only L overrides the single shared A's virtual function.
        8 => 23, // Each non-virtual A has a different final overrider.
        _ => unreachable!(),
    };
    (source, a + k + pair)
}

pub fn dispatch(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    match kind {
        0 => (format!("struct B {{ virtual int f() {{ return 99; }} }};
struct D : B {{ int x = {a}; int f() {{ return x + {k}; }} }};
int main() {{ D d; B* p = &d; return p->f(); }}"), a+k),
        1 => (format!("struct B {{ virtual int f(int n) {{ return 99; }} int call(int n) {{ return f(n); }} }};
struct D : B {{ int x = {a}; int f(int n) override final {{ return x+n; }} }};
int main() {{ D d; B& b = d; return b.call({k}); }}"), a+k),
        2 => (format!("struct B {{ virtual int f() {{ return {a}; }} }};
struct D : B {{ int f() override {{ return {k}; }} }};
int main() {{ D d; B& b = d; return 2*b.B::f() + b.f(); }}"), 2*a+k),
        3 => (format!("struct B {{ virtual int f() {{ return {a}; }} int g() {{ return 1; }} }};
struct D : B {{ int f(int x) {{ return x+1; }} int g() {{ return 2; }} }};
int main() {{ D d; B& b = d; return b.f() + d.f({k}) + 10*b.g() + d.g(); }}"), a+k+13),
        4 | 5 => phases(kind==5,a),
        6..=8 => diamond_dispatch(kind,a,k),
        9 => {
            let base = if flag { "Side, B" } else { "B, Side" };
            (format!("struct Side {{ int y = 3; }};
struct B {{ int& x; B(int& n) : x(n) {{}} virtual ~B() {{ x=2*x+1; }} }};
struct D : {base} {{ D(int& n) : B(n) {{}} ~D() override {{ x+={k}; }} }};
int main() {{ int n={a}; B* p = new D(n); delete p; return n; }}"), 2*(a+k)+1)
        }
        10 => (format!("struct B {{ virtual int f() {{ return 99; }} }};
struct D : B {{ int x = {a}; int f() override {{ return x; }} }};
struct Holder {{ D item; }};
int invoke(B& b) {{ return b.f(); }}
int main() {{ Holder h; h.item.x += {k}; return invoke(h.item); }}"), a+k),
        11 => (format!("struct B {{
  int& x;
  B(int& n) : x(n) {{}}
  virtual int f() {{ return 1; }}
  ~B() {{ x=5*x+f(); }}
}};
struct D : B {{
  int f() override {{ return 2; }}
  D(int& n) : B(n) {{ x=5*x+f(); throw {k}; }}
  ~D() {{ x+=100; }}
}};
int main() {{
  int n={a}; try {{ D d(n); }} catch (int e) {{ return (n+e)%251; }} return 255;
}}"), ((25*u16::from(a)+11+u16::from(k))%251) as u8),
        _ => unreachable!(),
    }
}

pub fn expired_dispatch() -> Vec<(String, &'static str)> {
    let types = "struct B { virtual int f() { return 1; } virtual ~B() {} }; struct D : B { int f() override { return 2; } };";
    [
        "B* p = nullptr; { D d; p = &d; } return p->f();",
        "B* p = new D; B& b = *p; delete p; return b.f();",
    ]
    .map(|body| {
        (
            format!("{types} int main() {{ {body} }}"),
            "object outside its lifetime",
        )
    })
    .into()
}

// Rust specifies the expected results. Instrumented cases also check each
// event against a bounded trace in the generated source.
// Sampling and shrinking never expose a native address through the exit code.
pub const MEMBERS: u8 = 12;

/// Encode construction and destruction by appending binary digits. Even two
/// consecutive owners leave the signed C++ counter below 20,000. The final
/// reduction is applied only at the observation point.
fn ordered_members(kind: u8, initial: u8, delta: u8, reversed: bool) -> (String, u8) {
    let first = u32::from(reversed);
    let second = 1 - first;
    let step = u32::from(delta) + 1;
    let construct = |x| (2 * x + first) * 2 + second;
    let destroy = |x| (2 * (x + step) + second) * 2 + first;
    let before = construct(u32::from(initial));
    let after = destroy(before);
    let (body, result) = match kind {
        0 => ("{ Owner o(n); }".to_owned(), after),
        1 => ("int saved = f(n); n += saved;".into(), after + before),
        2 => (
            "for (int i = 0; i < 2; ++i) { Owner o(n); if (!i) continue; break; }".into(),
            destroy(construct(after)),
        ),
        3 => ("Owner{n}; n *= 2;".into(), 2 * after),
        4 => (
            format!("Owner* p = new Owner(n); n += {step}; delete p;"),
            destroy(before + step),
        ),
        _ => unreachable!(),
    };
    let helper = if kind == 1 {
        "int f(int& n) { Owner o(n); return n; }"
    } else {
        ""
    };
    let source = format!(
        "struct Leaf {{
  int& x; int d;
  Leaf(int& n, int k) : x(n), d(k) {{ x = 2*x + d; }}
  ~Leaf() {{ x = 2*x + d; }}
}};
struct Owner {{
  Leaf a; Leaf b;
  Owner(int& n) : b(n, {second}), a(n, {first}) {{}}
  ~Owner() {{ a.x += {step}; }}
}};
{helper}
int main() {{ int n = {initial}; {body} return n % 251; }}"
    );
    (source, (result % 251) as u8)
}

pub fn member(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    match kind {
        0..=4 => ordered_members(kind, a, k, flag),
        5 => (
            format!(
                "struct Leaf {{ int v; Leaf() : v({a}) {{}} ~Leaf() {{}} }};
struct Owner {{ Leaf leaf; }};
int main() {{ Owner o; return o.leaf.v; }}"
            ),
            a,
        ),
        6 | 7 => {
            let (argument, expected) = if kind == 6 {
                ("o", 2 * a + 1 + k)
            } else {
                ("static_cast<Owner&&>(o)", a + 3 + k)
            };
            (
                format!(
                    "struct Leaf {{
  int v;
  Leaf(int n) : v(n) {{}}
  Leaf(const Leaf& s) : v(s.v + 1) {{}}
  Leaf(Leaf&& s) : v(s.v + 3) {{ s.v = 0; }}
  ~Leaf() {{}}
}};
struct Owner {{ Leaf leaf; Owner(int n) : leaf(n) {{}} }};
int main() {{ Owner o({a}); Owner t({argument}); t.leaf.v += {k}; return o.leaf.v + t.leaf.v; }}"
                ),
                expected,
            )
        }
        8 => (
            format!(
                "struct Leaf {{
  int& ref; int own;
  Leaf(int& n, int k) : ref(n), own(k) {{}}
  ~Leaf() {{ ++ref; }}
}};
struct Owner {{ Leaf a; Leaf b; Owner(int& n) : a(n, 1), b(n, {k}) {{}} }};
int main() {{
  int n = {a};
  {{ Owner o(n); Leaf& x = o.a; Leaf& y = o.b;
    if (&x == &y || &x != &o.a || &x.ref != &y.ref) return 255;
    x.ref += y.own; x.own = 2; n += y.own;
  }}
  return n;
}}"
            ),
            a + 2 * k + 2,
        ),
        9 => (
            format!(
                "struct Leaf {{ int& ref; Leaf(int& n) : ref(n) {{}} ~Leaf() {{ ++ref; }} }};
struct Owner {{ Leaf item; Owner(int& n) : item(n) {{}} }};
int main() {{
  int n = {a}; int* p = &n; {{ Owner o(n); p = &o.item.ref; }}
  *p += {k}; return n;
}}"
            ),
            a + 1 + k,
        ),
        10 => (
            format!(
                "struct Leaf {{ int v; Leaf(int n) : v(n) {{}} ~Leaf() {{}} }};
struct Owner {{ Leaf leaf{{{a}}}; int y = leaf.v + {k}; }};
int main() {{ Owner o; return o.y; }}"
            ),
            a + k,
        ),
        11 => (
            format!(
                "struct Leaf {{ int& x; Leaf(int& n) : x(n) {{}} ~Leaf() {{ x += {k}; }} }};
struct Middle {{ Leaf inner; Middle(int& n) : inner(n) {{}} ~Middle() {{ ++inner.x; }} }};
struct Owner {{ Middle mid; Owner(int& n) : mid(n) {{}} ~Owner() {{ mid.inner.x *= 2; }} }};
int main() {{ int n = {a}; {{ Owner o(n); }} return n; }}"
            ),
            2 * a + 1 + k,
        ),
        _ => unreachable!(),
    }
}

pub const EXPIRED: &str = "object outside its lifetime";

pub fn expired_members() -> Vec<(String, &'static str)> {
    let types = "struct Leaf { int x = 2; ~Leaf() {} }; struct Owner { Leaf item; };";
    [
        "int* p = nullptr; { Owner o; p = &o.item.x; } return *p;",
        "Leaf* p = nullptr; { Owner o; p = &o.item; } return p->x;",
        "Owner* p = new Owner; int& r = p->item.x; delete p; return r;",
    ]
    .map(|body| (format!("{types} int main() {{ {body} }}"), EXPIRED))
    .into()
}

pub const ARRAYS: u8 = 12;

/// Check the entire trace after the array goes out of scope. The original
/// integer updates are a separate payload check, bounded below 47,000.
fn ordered_array(kind: u8, a: u8, reverse: bool) -> (String, u8) {
    use super::trace_check::{Event, Kind, checker};
    let digits = if reverse { [2, 1, 0] } else { [0, 1, 2] };
    let event = |kind, slot| Event {
        kind,
        slot,
        generation: 1,
    };
    let expected = digits
        .iter()
        .flat_map(|&i| [event(Kind::Enter, i), event(Kind::Complete, i)])
        .chain(digits.iter().rev().map(|&i| event(Kind::Destroy, i)))
        .collect::<Vec<_>>();
    let check = checker(&expected);
    let result = digits
        .iter()
        .chain(digits.iter().rev())
        .fold(u32::from(a), |x, &d| 3 * x + u32::from(d));
    let init = format!(
        "{{{{trace, n, {}}}, {{trace, n, {}}}, {{trace, n, {}}}}}",
        digits[0], digits[1], digits[2]
    );
    let (class, body) = match kind {
        0 => ("", format!("{{ E values[3]{init}; }}")),
        1 => ("", format!("E* p = new E[3]{init}; delete[] p;")),
        2 => (
            "struct Item { E leaf; Item(Trace& t, int& x, int d) : leaf(t, x, d) {} };",
            format!("{{ Item values[3]{init}; }}"),
        ),
        _ => unreachable!(),
    };
    (
        format!(
            "{check}
struct E {{
  Trace& log; int& x; int digit;
  E(Trace& t, int& n, int d) : log(t), x(n), digit(d) {{
    log.push(0,digit,1);
    x = 3*x + digit;
    log.push(1,digit,1);
  }}
  ~E() {{ log.push(3,digit,1); x = 3*x + digit; }}
}};
{class}
int main() {{ Trace trace{{}}; int n = {a}; {body} if(n!={result}) return 0; return trace.accepted(); }}"
        ),
        1,
    )
}

pub fn record_array(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    if kind < 3 {
        return ordered_array(kind, a, flag);
    }
    let index = k % 3;
    let element =
        format!("struct T {{ int v; T() : v({a}) {{}} T(int x) : v(x) {{}} ~T() {{}} }};");
    let count = 2 + k % 2;
    let (body, expected) = match kind {
        3 => ("T xs[3]; return xs[0].v + xs[1].v + xs[2].v;".into(), 3 * a),
        4 => (
            format!("T xs[3]{{{{{k}}}, {{1}}}}; return xs[0].v + xs[1].v + xs[2].v;"),
            k + 1 + a,
        ),
        5 => (
            format!("T xs[2] = {{{a}, {k}}}; return xs[0].v + xs[1].v;"),
            a + k,
        ),
        6 => (
            format!(
                "int count = {count}; T* p = new T[count]{{}}; int v = 0;
for (int i = 0; i < count; ++i) v += p[i].v; delete[] p; return v;"
            ),
            count * a,
        ),
        7 => (
            format!(
                "int count = {count}; T* p = new T[count]{{{{{k}}}, {{1}}}}; int v = 0;
for (int i = 0; i < count; ++i) v += p[i].v; delete[] p; return v;"
            ),
            k + 1 + (count - 2) * a,
        ),
        8 => (
            format!(
                "T xs[3]; T* p = xs; T* end = p + 3; T& r = xs[{index}];
++r.v; if (p + {index} != &r || end - p != 3) return 255; return (p + {index})->v;"
            ),
            a + 1,
        ),
        9 => (
            format!("int count = 0; T* p = new T[count]{{}}; delete[] p; return {a};"),
            a,
        ),
        10 => {
            return (
                format!(
                    "struct T {{ int v; }};
int main() {{ T xs[3] = {{{{{a}}}, {{{k}}}, {{1}}}}; return xs[0].v + xs[1].v + xs[2].v; }}"
                ),
                a + k + 1,
            );
        }
        11 => (
            format!(
                "T* p = new T[3]; T& r = p[{index}]; r.v += {k}; int v = p[{index}].v; delete[] p; return v;"
            ),
            a + k,
        ),
        _ => unreachable!(),
    };
    (format!("{element}\nint main() {{ {body} }}"), expected)
}

pub fn invalid_arrays() -> Vec<(String, &'static str)> {
    let ty = "struct T { int v; T() : v(1) {} ~T() {} };";
    [
        (
            "T* p = nullptr; { T xs[2]; p = &xs[1]; } return p->v;",
            EXPIRED,
        ),
        (
            "T* p = new T[2]; T& r = p[1]; delete[] p; return r.v;",
            EXPIRED,
        ),
        ("T xs[2]; return xs[2].v;", "out-of-bounds access"),
        (
            "T* p = new T[2]; delete p; return 0;",
            "mismatched or invalid delete",
        ),
        (
            "T* p = new T[2]; delete[] (p + 1); return 0;",
            "delete of interior pointer",
        ),
    ]
    .into_iter()
    .map(|(body, error)| (format!("{ty} int main() {{ {body} }}"), error))
    .collect()
}

pub const EXCEPTIONS: u8 = 12;

/// Slot 3 is the owner's constructor body. It is reached only if both
/// member constructors complete. The array's third element uses slot 0.
fn partial_construction(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    use super::trace_check::{Event, Kind, checker};

    // N4861 [except.ctor]/3. Only the completed prefix unwinds. Preserve
    // the original scalar updates and check the exception code separately.
    let (completed, failed, digits): (&[u8], u8, &[u32]) = match (kind, flag) {
        (0, _) => (&[], 1, &[1]),
        (1, _) | (3 | 4, true) => (&[1], 2, &[1, 2, 1]),
        (2, _) => (&[1, 2], 3, &[1, 2, 2, 1]),
        (3 | 4, false) => (&[1, 2], 0, &[1, 2, 0, 2, 1]),
        _ => unreachable!(),
    };
    let event = |kind, slot| Event {
        kind,
        slot,
        generation: 1,
    };
    let expected = completed
        .iter()
        .flat_map(|&i| [event(Kind::Enter, i), event(Kind::Complete, i)])
        .chain([event(Kind::Enter, failed), event(Kind::Fail, failed)])
        .chain(completed.iter().rev().map(|&i| event(Kind::Destroy, i)))
        .collect::<Vec<_>>();
    let check = checker(&expected);
    let observed = digits.iter().fold(u32::from(a), |x, d| 3 * x + d);
    let part = format!(
        "struct Part {{
  Trace& log; int& x; int digit;
  Part(Trace& t, int& n, int tag, bool fail) : log(t), x(n), digit(tag) {{
    log.push(0,digit,1);
    x = 3*x + digit;
    if (fail) {{ log.push(2,digit,1); throw {k}; }}
    log.push(1,digit,1);
  }}
  ~Part() {{ log.push(3,digit,1); x = 3*x + digit; }}
}};"
    );
    let (owner, statement) = if kind < 3 {
        let owner = format!(
            "struct Owner {{
  Trace& log; int& x; Part a; Part b;
  Owner(Trace& t, int& n) : log(t), x(n), a(t, n, 1, {}), b(t, n, 2, {}) {{
    log.push(0,3,1); log.push(2,3,1); throw {k};
  }}
  ~Owner() {{ log.push(3,3,1); x += 42; }}
}};",
            kind == 0,
            kind == 1
        );
        let attempt = if flag {
            "Owner* p = new Owner(trace,n); delete p;"
        } else {
            "Owner local(trace,n);"
        };
        (owner, attempt.into())
    } else {
        let init = format!("{{{{trace,n,1,false}}, {{trace,n,2,{flag}}}, {{trace,n,0,true}}}}");
        let attempt = if kind == 3 {
            format!("Part values[3]{init};")
        } else {
            format!("Part* p = new Part[3]{init}; delete[] p;")
        };
        (String::new(), attempt)
    };
    (
        format!(
            "{check}
{part}
{owner}
int main() {{
  Trace trace{{}};
  int n = {a};
  try {{ {statement} }} catch (int code) {{
    if (code != {k} || n != {observed}) return 0;
    return trace.accepted();
  }}
  return 255;
}}"
        ),
        1,
    )
}

pub fn exception(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    match kind {
        0..=4 => partial_construction(kind, a, k, flag),
        5 => (
            format!(
                "struct G {{
  int& n; int d;
  G(int& x, int v) : n(x), d(v) {{}}
  ~G() {{ n = 2*n + d; }}
}};
void fail(int& x) {{ G inner(x, 1); throw {k}; }}
int main() {{
  int n = {a};
  try {{ G outer(n, 0); fail(n); }} catch (...) {{ return n % 251; }}
  return 255;
}}"
            ),
            ((4 * u16::from(a) + 2) % 251) as u8,
        ),
        6 => (
            format!(
                "int main() {{
  try {{ try {{ throw {a}; }} catch (int copy) {{ copy += {k}; throw; }} }}
  catch (int code) {{ return code; }}
}}"
            ),
            a,
        ),
        7 => (
            format!(
                "int main() {{
  int* p = nullptr;
  try {{ try {{ throw {a}; }} catch (int& e) {{ p = &e; e += {k}; throw; }} }}
  catch (int& code) {{ if (p != &code) return 255; return code; }}
}}"
            ),
            a + k,
        ),
        8 => (
            format!(
                "void relay() {{ throw; }}
int main() {{
  try {{ try {{ throw {a}; }} catch (...) {{ relay(); }} }}
  catch (int code) {{ return code + {k}; }}
  return 255;
}}"
            ),
            a + k,
        ),
        9 => (
            format!(
                "int main() {{
  try {{ int n = {flag} ? throw {a} : {k}; return n; }}
  catch (int code) {{ return code; }}
}}"
            ),
            if flag { a } else { k },
        ),
        10 => (
            format!(
                "int main() {{
  try {{
    try {{ throw {a}; }} catch (int& e) {{
      try {{ throw {k}; }} catch (int second) {{ e += second; }}
      throw;
    }}
  }} catch (int result) {{ return result; }}
}}"
            ),
            a + k,
        ),
        11 => (
            format!(
                "int main() {{
  int x = {a};
  try {{ if ({flag}) throw {k}; ++x; }}
  catch (int code) {{ x += code; }}
  catch (...) {{ return 255; }}
  return x;
}}"
            ),
            a + if flag { k } else { 1 },
        ),
        _ => unreachable!(),
    }
}

pub fn expired_exceptions() -> Vec<(String, &'static str)> {
    [
        "int main() { int* p = nullptr; try { int x = 5; p = &x; throw 2; } catch (...) { return *p; } }",
        "int main() { int* p = nullptr; try { throw 3; } catch (int& e) { p = &e; } return *p; }",
        "struct Leaf { int n; Leaf(int*& out) : n(3) { out = &n; } ~Leaf() {} }; struct Owner { Leaf inner; Owner(int*& out) : inner(out) { throw 1; } }; int main() { int* p = nullptr; try { Owner o(p); } catch (int e) { return *p; } return 0; }",
    ].map(|source| (source.into(), EXPIRED)).into()
}

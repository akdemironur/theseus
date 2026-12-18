// N4861 [dcl.init]/17.5,17.6.2.2, [class.temporary]/4,6.10,
// [except.ctor]/2–3. Multi-expression arrays use the specific /17.5
// rule with CWG 2708's correction to the general restriction in /14.
pub const SHAPES: u8 = 24;
const MARKER: &str = "struct D { int* p; int id; ~D() { *p *= 2; *p += id; } };";
const BOX: &str = "struct R { const D& d; };";

pub fn parens(kind: u8, a: u8, k: u8, toggle: bool) -> (String, u8) {
    let lo = k + 1;
    let hi = lo + 10;
    let (x, y) = if toggle { (hi, lo) } else { (lo, hi) };
    let first = format!("D{{&n,{x}}}");
    let second = format!("D{{&n,{y}}}");
    let pair = 2 * y + x;
    let run = |decl: &str, body: String, expected: u8| {
        (format!("{decl}\nint main() {{\n  {body}\n}}"), expected)
    };
    let scoped = |decl: &str, body: String, log: u8| {
        run(
            &format!("{MARKER}\n{decl}"),
            format!(
                "int n=0;
  {{
    {body}
  }}
  return n+{a};"
            ),
            log + a,
        )
    };
    match kind {
        // Each initialization, including its side effects, precedes the next.
        0 => run(
            "int next(int& i) { return i++; }\nstruct P { int a; int b; int c; };",
            format!(
                "int n={a};
  P p(next(n),next(n),next(n));
  if (p.a!={a} || p.c!={} || n!={}) return 255;
  return p.b+{x};",
                a + 2,
                a + 3
            ),
            a + 1 + x,
        ),
        1 => run(
            "struct P { int a; int b; int c; };",
            format!("P p({a},p.a+{x},p.b+{y}); return p.c;"),
            a + x + y,
        ),
        // Narrowing conversions are permitted here. The fractional part
        // is exactly representable and all values are in range for int.
        2 => run(
            "struct P { int i; bool b; unsigned u; };",
            format!(
                "double v={a}.75;
  P p(v,{x},-1);
  if (!p.b || p.u!=4294967295u) return 255;
  return p.i+{x};"
            ),
            a + x,
        ),
        // Omitted suffixes use the default member initializer, then
        // value-initialization for fields with no default.
        3 => run(
            &format!("struct P {{ int a; int b=a+{x}; int z; }};"),
            format!("P p({a}); if (p.z!=0) return 255; return p.b;"),
            a + x,
        ),
        4 => run(
            &format!(
                "int fail() {{ throw 1; }}\nstruct P {{ int a=fail(); int b=++a; int c=b+{x}; }};"
            ),
            format!("P p({a}); if (p.a!=p.b) return 255; return p.c;"),
            a + 1 + x,
        ),
        5 => {
            let inner = if toggle {
                format!("I({a},{x})")
            } else {
                format!("I{{{a},{x}}}")
            };
            run(
                "struct I { int x; int y; };\nstruct P { I i; int z; };",
                format!("P p({inner},{y}); return p.i.x+p.i.y+p.z;"),
                a + x + y,
            )
        }
        6 => scoped(
            "struct P { D a; D b; };",
            format!("P p({first},{second}); if (n!=0 || p.b.id!={y}) return 255;"),
            pair,
        ),
        // A later explicit initializer or an omitted member can throw.
        // Destroy completed members in reverse order, never the owner.
        7 | 8 => {
            let (suffix, args) = if kind == 7 {
                ("", format!("{first},{second},fail()"))
            } else {
                ("=fail()", format!("{first},{second}"))
            };
            scoped(
                &format!(
                    "int fail() {{ throw {k}; }}
struct P {{ D a; D b; int code{suffix}; ~P() {{ *a.p=255; }} }};"
                ),
                format!(
                    "try {{ P p({args}); return 255; }}
    catch (int code) {{ if (code!={k}) return 255; }}"
                ),
                pair,
            )
        }
        // A temporary bound to a reference element survives through this
        // full-expression only. Its braced counterpart survives the block.
        // No access to any dangling reference is needed.
        9 => scoped(
            BOX,
            format!(
                "R p({first});
    if (n!={x}) return 255;
    R q{{{second}}};
    if (n!={x}) return 255;"
            ),
            2 * x + y,
        ),
        10 => scoped(
            &format!("struct R {{ const D& d; int* p; ~R() {{ *p += {y}; }} }};"),
            format!("R p({first},&n); if (n!={x}) return 255;"),
            x + y,
        ),
        11 => run(
            "struct P { int& r; int step; };",
            format!("int n={a}; P p(n,{x}); p.r+=p.step; return n;"),
            a + x,
        ),
        12 => run(
            &format!("struct P {{ int a; int& r=a; int b=r+{x}; }};"),
            format!("P p({a}); p.r+={k}; return p.a+p.b;"),
            2 * a + x + k,
        ),
        13 => run(
            "",
            format!("int v[4]({a}); if (v[1] || v[2] || v[3]) return 255; return v[0]+{x};"),
            a + x,
        ),
        14 => run("", format!("int v[]({a}.75); return v[0]+{x};"), a + x),
        15 => run(
            &format!("struct I {{ int a; int b=a+{x}; }};"),
            format!(
                "I v[3](I{{{a},{y}}});
  if (v[1].a || v[2].a || v[1].b!={x} || v[2].b!={x}) return 255;
  return v[0].a+v[0].b;"
            ),
            a + y,
        ),
        16 => scoped(
            "",
            format!("D v[1]({first}); if (n!=0 || v[0].id!={x}) return 255;"),
            x,
        ),
        17 => scoped(
            "struct P { const D& a; const D& b; };",
            format!("P p({first},{second}); if (n!={pair}) return 255;"),
            pair,
        ),
        18 => scoped(
            "struct P { const int& i; };",
            format!("P p({first}.id); if (n!={x}) return 255;"),
            x,
        ),
        // A reference parameter's temporary remains alive while the
        // second member initializer runs and expires before the check.
        19 => scoped(
            "int read(const D& d) { return d.id; }\nstruct P { int a; int b; };",
            format!(
                "P p(read({first}),n);
    if (p.a!={x} || p.b!=0 || n!={x}) return 255;"
            ),
            x,
        ),
        // A known bound leaves a zeroed suffix. An inferred bound has
        // exactly as many elements as there are expressions.
        20 => run(
            "int next(int& i) { return i++; }",
            format!(
                "int n={a};
  int v[4](next(n),next(n),next(n));
  if (v[0]!={a} || v[2]!={} || v[3]!=0) return 255;
  return v[1]+{x};",
                a + 2
            ),
            a + 1 + x,
        ),
        21 => run(
            "",
            format!(
                "int v[]({a}.75,{x},{y});
  int (&r)[3]=v;
  return r[0]+r[1]+r[2];"
            ),
            a + x + y,
        ),
        22 => scoped(
            "",
            format!("D v[]({first},{second}); if (n!=0 || v[1].id!={y}) return 255;"),
            pair,
        ),
        23 => scoped(
            &format!("int fail() {{ throw {y}; }}"),
            format!(
                "try {{ D v[2]({first},D{{&n,fail()}}); return 255; }}
    catch (int code) {{ if (code!={y}) return 255; }}"
            ),
            x,
        ),
        _ => unreachable!(),
    }
}

// Lean only. Extending the enclosing aggregate does not extend the
// temporary bound to its reference member in a parenthesized initializer.
pub fn invalid() -> Vec<(String, &'static str)> {
    [
        include_str!("../../../tests/paren_dangling.cpp"),
        "struct D { int id; }; struct R { const D& d; };
int main() { R r(D{42}); return r.d.id; }",
    ]
    .into_iter()
    .map(|source| (source.to_owned(), "object outside its lifetime"))
    .collect()
}

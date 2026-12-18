// N4861 [class.temporary]/4,6–7, [dcl.init.aggr] and [except.ctor]/2–3.
// All class initializers use braces and all classes are aggregates.
// The log outlives every J. A failed timing or identity check returns 255.
pub const SHAPES: u8 = 22;

const MARKER: &str = "struct J { int* log; int id; ~J() { *log *= 2; *log += id; } };";
const HOLDER: &str = "struct R { const J& j; };";
const READ: &str = "int read(const J& j) { return j.id; }";
const PASS: &str = "const J& pass(const J& j) { return j; }";

pub fn extended(kind: u8, a: u8, k: u8, toggle: bool) -> (String, u8) {
    let lo = k + 1;
    let hi = lo + 10;
    let (x, y) = if toggle { (hi, lo) } else { (lo, hi) };
    let z = lo + 20;
    let owner = if toggle { "R r" } else { "const R& r=R" };
    let first = format!("J{{&n,{x}}}");
    let second = format!("J{{&n,{y}}}");
    let index = usize::from(toggle);
    let selected = [x, y][index];
    // Check the state inside the block, then independently check the
    // full destruction order through the return value outside the block.
    let scoped = |decl: &str, body: String, log: u8| {
        (
            format!(
                "{MARKER}
{decl}
int main() {{
  int n=0;
  {{
    {body}
  }}
  return n+{a};
}}"
            ),
            log + a,
        )
    };
    match kind {
        0..=2 => {
            let outer = match kind {
                0 => "const R& r=R",
                1 => "const R& r=",
                _ => "R r",
            };
            scoped(
                HOLDER,
                format!(
                    "{outer}{{{first}}};
    if (n!=0 || r.j.id!={x} || r.j.log!=&n) return 255;"
                ),
                x,
            )
        }
        // The owner completes after J and is destroyed first. Its
        // destructor uses a separate pointer to the enclosing log.
        3 => {
            let outer = if toggle {
                "const R& r="
            } else {
                "const R& r=R"
            };
            scoped(
                &format!(
                    "struct R {{ const J& j; int* log; ~R() {{ *log *= 2; *log += {y}; }} }};"
                ),
                format!("{outer}{{{first},&n}}; if (n!=0) return 255;"),
                2 * y + x,
            )
        }
        4 => {
            let outer = if toggle { "T t" } else { "const T& t=T" };
            scoped(
                &format!("{HOLDER}\nstruct T {{ const R& r; }};"),
                format!("{outer}{{R{{{first}}}}}; if (n!=0 || t.r.j.id!={x}) return 255;"),
                x,
            )
        }
        5 => scoped(
            "struct R { const J& left; const J& right; };",
            format!(
                "{owner}{{{first},{second}}};
    if (n!=0 || r.left.id!={x} || r.right.id!={y}) return 255;"
            ),
            2 * y + x,
        ),
        // Binding to a non-reference subobject extends the complete R.
        6 => scoped(
            "struct R { const J& j; int tag; };",
            format!("const int& v=R{{{first},{y}}}.tag; if (n!=0 || v!={y}) return 255;"),
            x,
        ),
        7 => scoped(
            "struct R { const J& j; int tags[2]; };",
            format!(
                "const int& v=R{{{first},{{{x},{y}}}}}.tags[{index}];
    if (n!=0 || v!={selected}) return 255;"
            ),
            x,
        ),
        // Only the temporary bound directly to the reference field
        // survives. The argument to read dies at the declaration's end.
        8 | 9 => {
            let (fields, init) = if kind == 8 {
                ("const J& j; int value;", format!("{first},read({second})"))
            } else {
                ("int value; const J& j;", format!("read({second}),{first}"))
            };
            scoped(
                &format!("{READ}\nstruct R {{ {fields} }};"),
                format!(
                    "{owner}{{{init}}};
    if (n!={y} || r.j.id!={x} || r.value!={y}) return 255;"
                ),
                2 * y + x,
            )
        }
        // A call returning a reference does not relay lifetime extension.
        // Never use the dangling field. A later local records scope exit.
        10 => scoped(
            &format!("{HOLDER}\n{PASS}"),
            format!(
                "{owner}{{pass({second})}}; if (n!={y}) return 255;
    J last{{&n,{x}}};"
            ),
            2 * y + x,
        ),
        11 => scoped(
            &format!("{PASS}\nstruct R {{ const J& keep; const J& other; }};"),
            format!(
                "{owner}{{{first},pass({second})}};
    if (n!={y} || r.keep.id!={x}) return 255;"
            ),
            2 * y + x,
        ),
        // A later initializer throws. J must be gone by handler entry,
        // and the incomplete R must never run its own destructor.
        12 => (
            format!(
                "{MARKER}
struct R {{ int* log; const J& j; int tag; ~R() {{ *log=100; }} }};
int fail() {{ throw {y}; }}
int main() {{
  int n=0;
  try {{ {owner}{{&n,{first},fail()}}; return 255; }}
  catch (int code) {{ if (n!={x}) return 255; return n+code+{a}; }}
}}"
            ),
            x + y + a,
        ),
        // The completed owner is left by exception instead of fallthrough.
        13 => (
            format!(
                "{MARKER}
{HOLDER}
int main() {{
  int n=0;
  try {{ {owner}{{{first}}}; if (n!=0) return 255; throw r.j.id; }}
  catch (int code) {{ return n+code+{a}; }}
}}"
            ),
            2 * x + a,
        ),
        // Bind an array temporary through the aggregate's reference
        // member. Its elements are destroyed in reverse index order.
        14 => scoped(
            "struct R { const J (&items)[2]; };",
            format!(
                "{owner}{{{{{{&n,{x}}},{{&n,{y}}}}}}};
    if (n!=0 || r.items[{index}].id!={selected}) return 255;"
            ),
            2 * y + x,
        ),
        // Each element of an automatic array extends its own J.
        15 => scoped(
            HOLDER,
            format!(
                "R items[2]{{{{{first}}},{{{second}}}}};
    if (n!=0 || items[{index}].j.id!={selected}) return 255;"
            ),
            2 * y + x,
        ),
        // Binding one element of an array temporary keeps both alive.
        16 => scoped(
            &format!("{HOLDER}\nusing A=R[2];"),
            format!(
                "const R& r=A{{{{{first}}},{{{second}}}}}[{index}];
    if (n!=0 || r.j.id!={selected}) return 255;"
            ),
            2 * y + x,
        ),
        17 => scoped(
            &format!("{HOLDER}\nusing A=J[2];"),
            format!(
                "{owner}{{A{{{{&n,{x}}},{{&n,{y}}}}}[{index}]}};
    if (n!=0 || r.j.id!={selected}) return 255;"
            ),
            2 * y + x,
        ),
        // The reference field can also select one non-reference member
        // of a complete temporary with two owned markers.
        18 => {
            let field = if toggle { "b" } else { "a" };
            scoped(
                &format!("{HOLDER}\nstruct Q {{ J a; J b; }};"),
                format!(
                    "{owner}{{Q{{{{&n,{x}}},{{&n,{y}}}}}.{field}}};
    if (n!=0 || r.j.id!={selected}) return 255;"
                ),
                2 * y + x,
            )
        }
        // A scalar temporary and a temporary scalar array each need
        // to retain their storage even though no destructor is visible.
        19 => (
            format!(
                "struct R {{ const int& value; const int (&items)[2]; }};
int main() {{ {owner}{{{a},{{{x},{y}}}}}; return r.value+r.items[{index}]; }}"
            ),
            a + selected,
        ),
        20 => scoped(
            HOLDER,
            format!(
                "J before{{&n,{z}}}; {owner}{{{first}}}; J after{{&n,{y}}};
    if (n!=0) return 255;"
            ),
            4 * y + 2 * x + z,
        ),
        // A member access that names a reference field cannot extend
        // the R temporary. Only the independent log is accessed afterwards.
        21 => scoped(
            HOLDER,
            format!(
                "const J& unused=R{{{second}}}.j; if (n!={y}) return 255;
    J last{{&n,{x}}};"
            ),
            2 * y + x,
        ),
        _ => unreachable!(),
    }
}

// Lean only. Neither a call returning a reference nor access through a
// reference member extends the lifetime of the original temporary.
// Even a directly extended referent expires when its owner leaves scope.
pub fn invalid() -> Vec<(String, &'static str)> {
    [
        "const R& r=R{pass(J{42})}; return r.j.id;",
        "const J& x=R{J{42}}.j; return x.id;",
        "const J* p=nullptr; { R r{J{42}}; p=&r.j; } return p->id;",
    ]
    .into_iter()
    .map(|body| {
        (
            format!("struct J {{ int id; }};\n{HOLDER}\n{PASS}\nint main() {{ {body} }}"),
            "object outside its lifetime",
        )
    })
    .collect()
}

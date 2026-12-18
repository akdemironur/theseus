// N4861 [dcl.init]/17.6.1, [dcl.init.list]/3.2, [expr.cond],
// [class.temporary]/4,6–7. D's destructor alone records its lifetime.
// No test reads a reference member, even when a compiler ends D early.
pub const SHAPES: u8 = 20;
pub const STRICT: u8 = 18;

const PASS: &str = "const D& pass(const D& d) { return d; }";
const USE: &str = "int use(const R&) { return 0; }";
const FIELD: &str = "struct E { R r; };";
const ARRAY: &str = "struct F { R v[1]; };";
const MIX: &str = "struct X { const D& d; int v; };";

// Save the log after the initializer's full-expression and before any
// delete. The final value observes destruction at block exit as well.
fn program(
    extra: &str,
    stmt: String,
    cleanup: &str,
    offset: u8,
    early: u8,
    end: u8,
) -> (String, u8) {
    let source = format!(
        "struct D {{ int* p; int tag; ~D() {{ *p *= 2; *p += tag; }} }};
struct R {{ const D& d; }};
{extra}
int main() {{
  int n=0;
  int early=0;
  {{
    {stmt}
    early=n;
    {cleanup}
  }}
  return 10*early+n+{offset};
}}"
    );
    (source, 10 * early + end + offset)
}

// Routine differential tests. A temporary bound to a reference parameter,
// a reference selected through a call, the left operand of a comma or a
// new-initializer must not inherit the local declaration's lifetime.
pub fn prvalues(kind: u8, a: u8, k: u8, toggle: bool) -> (String, u8) {
    let (x, y) = if toggle { (2, 4) } else { (4, 2) };
    let d = format!("D{{&n,{x}}}");
    let r = format!("R{{{d}}}");
    let arg = format!("D{{&n,{y}}}");
    let regular =
        |extra: &str, stmt: String, early: u8, end: u8| program(extra, stmt, "", a + k, early, end);
    let live = |extra: &str, stmt: String| regular(extra, stmt, 0, x);
    let short = |extra: &str, stmt: String| regular(extra, stmt, x, x);
    match kind {
        0 => live("", format!("R r{{{d}}};")),
        1 => live("", format!("R r={{{d}}};")),
        2 => live(FIELD, format!("E e{{{{{d}}}}};")),
        3 => live("", format!("R rows[1]{{{{{d}}}}};")),
        4 => live("", format!("R r{{{toggle}?D{{&n,2}}:D{{&n,4}}}};")),
        5 => short(PASS, format!("R r=R{{pass({d})}};")),
        6 => short("", format!("R r=R{{{r}.d}};")),
        7 => short(USE, format!("int value=use({r});")),
        8 => short("", format!("{r};")),
        9 => program("", format!("R* p=new R({r});"), "delete p;", a + k, x, x),
        10 => program(
            "",
            format!("R* p=new R[1]{{{r}}};"),
            "delete[] p;",
            a + k,
            x,
            x,
        ),
        11 => program(
            FIELD,
            format!("E* p=new E{{{r}}};"),
            "delete p;",
            a + k,
            x,
            x,
        ),
        12 => regular(
            &format!("{MIX}\n{USE}"),
            format!("X r{{{d},use(R{{{arg}}})}};"),
            y,
            2 * y + x,
        ),
        13 => regular("", format!("R r{{(R{{{arg}}},{d})}};"), y, 2 * y + x),
        14 => live(FIELD, format!("const R& r=E{{{r}}}.r;")),
        15 => live("using A=R[1];", format!("const R& r=A{{{r}}}[0];")),
        16 => short(
            PASS,
            format!("R r={toggle}?R{{pass(D{{&n,2}})}}:R{{pass(D{{&n,4}})}};"),
        ),
        17 => short(USE, format!("int value=use({{{d}}});")),
        18 => program("", format!("R* p=new R{{{d}}};"), "delete p;", a + k, x, x),
        19 => regular(
            &format!("{MIX}\n{PASS}\n{USE}"),
            format!("X r=X{{pass({d}),use(R{{{arg}}})}};"),
            2 * y + x,
            2 * y + x,
        ),
        _ => unreachable!(),
    }
}

// Lean-only exact checks in the regular suite. GCC and Clang disagree.
// Keep their observations separate from these language-derived results.
pub fn strict(kind: u8, a: u8, k: u8, toggle: bool) -> (String, u8) {
    let (x, y) = if toggle { (2, 4) } else { (4, 2) };
    let d = format!("D{{&n,{x}}}");
    let r = format!("R{{{d}}}");
    let arg = format!("D{{&n,{y}}}");
    let cond = format!("{toggle}?R{{D{{&n,2}}}}:R{{D{{&n,4}}}}");
    let live = |extra: &str, stmt: String| program(extra, stmt, "", a + k, 0, x);
    let mixed = |extra: &str, stmt: String| program(extra, stmt, "", a + k, y, 2 * y + x);
    match kind {
        0 => live("", format!("R r={r};")),
        1 => live("", format!("const R r={r};")),
        2 => live("", format!("R r{{{r}}};")),
        3 => live("", format!("R r({r});")),
        4 => live("", format!("R r=({r});")),
        5 => live(FIELD, format!("E e{{{r}}};")),
        6 => live(FIELD, format!("E e{{.r={r}}};")),
        7 => live("", format!("R r=R{{.d={d}}};")),
        8 => live("", format!("R rows[1]{{{r}}};")),
        9 => live(ARRAY, format!("F f{{{{{r}}}}};")),
        10 => live("", format!("R r={cond};")),
        11 => live(FIELD, format!("E e{{{cond}}};")),
        12 => live("", format!("R rows[1]{{{cond}}};")),
        13 => live("", format!("const R& r={cond};")),
        14 => live("", format!("R r=R{{{toggle}?D{{&n,2}}:D{{&n,4}}}};")),
        15 => mixed(
            &format!("{MIX}\nint read(const D& d) {{ return d.tag; }}"),
            format!("X r=X{{{d},read({arg})}};"),
        ),
        16 => mixed(
            &format!("{MIX}\n{USE}"),
            format!("X r=X{{{d},use(R{{{arg}}})}};"),
        ),
        17 => mixed("", format!("R r=R{{({arg},{d})}};")),
        _ => unreachable!(),
    }
}

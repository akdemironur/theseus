// Each row is an array object [dcl.array]. The tests keep arithmetic within
// its own array, even when one row ends exactly where the next row begins.
pub const SHAPES: u8 = 14;

fn owner(types: &str, body: &str, heap: bool, expected: u8) -> (String, u8) {
    let (create, release) = if heap {
        ("O* p=new O; O& x=*p;", "delete p;")
    } else {
        ("O x;", "")
    };
    (
        format!("{types}\nint main() {{ {create} {body} {release} return n; }}"),
        expected,
    )
}

// [class.base.init], [class.dtor], [except.ctor]. Observe constructor
// entry, completion or failure, and destruction for each E. The containing
// O adds a destructor-body event before its members. Its copy remains
// implicit. Source and destination occupy different slots, each used once.
fn trace(kind: u8, a: u8, k: u8, heap: bool) -> (String, u8) {
    use super::trace_check::{Event, Kind, checker};
    let copy = kind == 10;
    let fail = if kind == 8 { 0 } else { 3 + k % 2 };
    let event = |kind, id| Event {
        kind,
        slot: a + id,
        generation: 1,
    };
    let completed = |id| [event(Kind::Enter, id), event(Kind::Complete, id)];
    // The source (if any) outlives the failed destination and its handler.
    let mut expected = Vec::new();
    if copy {
        expected.extend((1..=4).flat_map(completed));
    }
    let base = if copy { 5 } else { 0 };
    let prefix = if fail == 0 { 4 } else { fail - 1 };
    expected.extend((1..=prefix).flat_map(|i| completed(base + i)));
    if fail == 0 {
        expected.push(event(Kind::Destroy, 5));
    } else {
        expected.push(event(Kind::Enter, base + fail));
        expected.push(event(Kind::Fail, base + fail));
    }
    expected.extend((1..=prefix).rev().map(|i| event(Kind::Destroy, base + i)));
    if copy {
        expected.extend((1..=5).rev().map(|i| event(Kind::Destroy, i)));
    }
    let first = if copy { "O source(trace);" } else { "" };
    let arg = if copy { "source" } else { "trace" };
    let run = if heap {
        format!("O* p=new O({arg}); delete p;")
    } else {
        format!("O x({arg});")
    };
    let body = if fail == 0 {
        run
    } else {
        format!(
            "int caught=-1; try {{ {run} }} catch(int code) {{ caught=code; }}
    if(caught!={k}) return 0;"
        )
    };
    let check = checker(&expected);
    let failing_slot = if fail == 0 { 0 } else { a + base + fail };
    let source = format!(
        "{check}
struct E {{
  Trace& out; int slot;
  E(Trace& t,int i):out(t),slot({a}+i) {{ log(); }}
  E(const E& e):out(e.out),slot(e.slot+5) {{ log(); }}
  void log() {{
    out.push(0,slot,1);
    if(slot=={failing_slot}) {{ out.push(2,slot,1); throw {k}; }}
    out.push(1,slot,1);
  }}
  ~E() {{ out.push(3,slot,1); }}
}};
struct O {{
  E v[2][2];
  O(Trace& t):v{{{{{{t,1}},{{t,2}}}},{{{{t,3}},{{t,4}}}}}} {{}}
  ~O() {{ v[0][0].out.push(3,v[0][0].slot+4,1); }}
}};
int main() {{
  Trace trace{{}};
  {{ {first} {body} }}
  return trace.accepted();
}}"
    );
    (source, 1)
}

pub fn matrix(kind: u8, a: u8, k: u8, heap: bool) -> (String, u8) {
    match kind {
        0 => {
            let rows = 2 + k % 3;
            owner(
                &format!("struct O {{ int v[{rows}][3]={{{{{a},1}},{{{k}}}}}; }};"),
                &format!(
                    "int n=0;
  for(int i=0;i<{rows};++i) for(int j=0;j<3;++j) n+=x.v[i][j];"
                ),
                heap,
                a + k + 1,
            )
        }
        1 => owner(
            "struct O { int v[2][3]; };",
            &format!(
                "int (*whole)[2][3]=&x.v; int (*row)[3]=*whole;
  if(&x.v[1]-row!=1 || row[0]+3!=row[1]) return 255;
  row[1][2]={a}; int& ref=(*whole)[1][2]; ref+={k}; int n=x.v[1][2];"
            ),
            heap,
            a + k,
        ),
        2 => owner(
            "struct O { int v[2][2][3]{}; };",
            &format!(
                "unsigned long token=reinterpret_cast<unsigned long>(x.v+1);
  int (*q)[2][3]=reinterpret_cast<int (*)[2][3]>(token);
  if(q!=&x.v[1] || x.v[0]+2!=*q || x.v[0][1]+3!=(*q)[0]) return 255;
  (*q)[1][2]={a}; x.v[0][1][2]={k}; int n=x.v[0][1][2]+x.v[1][1][2];"
            ),
            heap,
            a + k,
        ),
        3 => owner(
            &format!(
                "struct E {{ int n; E(int i):n(i){{}} }};
struct O {{
  int v[2][2]; E e[2][2];
  O():v{{{{{a},v[0][0]+1}},{{v[0][1]+{k},v[1][0]+1}}}},
      e{{{{{{v[0][0]}},{{e[0][0].n+1}}}},{{{{e[0][1].n+{k}}},{{e[1][0].n+1}}}}}} {{}}
}};"
            ),
            "int n=x.v[1][1]+x.e[1][1].n;",
            heap,
            2 * (a + k + 2),
        ),
        4 => owner(
            &format!("struct O {{ int v[2][2][2]{{{{{{{a}}}}}}}; }};"),
            &format!(
                "x.v[1][1][1]={k}; O y=x; ++y.v[0][0][0]; ++x.v[1][1][1];
  int n=x.v[0][0][0]+y.v[0][0][0]+x.v[1][1][1]+y.v[1][1][1]+y.v[1][1][0];"
            ),
            heap,
            2 * (a + k + 1),
        ),
        5 => owner(
            &format!(
                "struct E {{ int n; E():n({k}){{}} E(int i):n(i){{}} }};
struct O {{ E v[2][2][2]{{{{{{{{{a}}}}}}}}}; }};"
            ),
            "int n=0;
  for(int i=0;i<2;++i) for(int j=0;j<2;++j) for(int c=0;c<2;++c) n+=x.v[i][j][c].n;",
            heap,
            a + 7 * k,
        ),
        6 => owner(
            &format!(
                "struct E {{
  E* self; int v;
  E():self(this),v({a}){{}}
  E(const E& e):self(this),v(e.v+1){{}}
  E(E&& e):self(this),v(e.v+2){{e.v=0;}}
}};
struct O {{ E cells[2][2]; }};"
            ),
            &format!(
                "x.cells[1][1].v+={k}; O y=x; O z=static_cast<O&&>(y);
  for(int i=0;i<2;++i) for(int j=0;j<2;++j)
    if(z.cells[i][j].self-z.cells[i]!=j || y.cells[i][j].v!=0) return 255;
  int n=x.cells[1][1].v+z.cells[1][1].v;"
            ),
            heap,
            2 * (a + k) + 3,
        ),
        7 => owner(
            // The first copy changes a later source element [class.copy.ctor].
            &format!(
                "struct E {{
  int n; E* later;
  E():n({a}),later(nullptr){{}}
  E(const E& e):n(e.n),later(nullptr){{if(e.later) e.later->n+={k}+1;}}
}};
struct O {{ E v[2][3]; }};"
            ),
            "x.v[0][0].later=&x.v[1][2]; O y=x; int n=y.v[0][0].n+y.v[1][2].n;",
            heap,
            2 * a + k + 1,
        ),
        8..=10 => trace(kind, a, k, heap),
        11 => owner(
            &format!(
                "struct E {{ int& r; E(int& i):r(i){{}} }};
struct O {{
  int values[2][2]{{{{{a}}},{{0,{k}}}}};
  E cells[2][2];
  O():cells{{{{{{values[0][0]}},{{values[0][1]}}}},{{{{values[1][0]}},{{values[1][1]}}}}}} {{}}
}};"
            ),
            "O y=x; ++y.cells[0][0].r; ++y.cells[1][1].r;
  int n=x.values[0][0]+x.values[1][1]+y.values[0][0]+y.values[1][1];",
            heap,
            2 * (a + k + 1),
        ),
        12 => owner(
            &format!(
                "struct O {{ int v[2][3]{{{{{a}}},{{{k}}}}}; }};
int (&select(O& o))[3] {{ return o.v[1]; }}
void add(int (&r)[3], int n) {{ r[0]+=n; }}"
            ),
            "int (&r)[3]=select(x); add(r,x.v[0][0]);
  int n=&r==x.v+1 ? x.v[1][0] : 255;",
            heap,
            a + k,
        ),
        13 => {
            // Binding directly to a subarray extends the complete object's
            // lifetime. A temporary passed through a function would expire.
            let row = u8::from(heap);
            (
                format!(
                    "struct O {{ int v[2][2]{{{{{a}}},{{{k}}}}}; ~O(){{}} }};
int main() {{ const int (&r)[2]=O{{}}.v[{row}]; return r[0]+r[1]; }}"
                ),
                if heap { k } else { a },
            )
        }
        _ => unreachable!(),
    }
}

// Never run these sources natively. One-past and the next row's first
// element can compare equal, but arithmetic retains the original array.
pub fn invalid() -> Vec<(String, &'static str)> {
    let program = |body: &str| format!("struct M{{int a[2][3];}}; int main(){{{body}}}");
    vec![
        (program("M m{}; return m.a[0][3];"), "out-of-bounds access"),
        (
            program("M m{}; return m.a[1]-(m.a[0]+3);"),
            "pointer subtraction across objects",
        ),
        (
            program("M m{}; return m.a[1][-1];"),
            "pointer arithmetic outside array",
        ),
        (
            program("M m; m.a[1][0]=42; return m.a[0][0];"),
            "indeterminate",
        ),
        (
            program("M m{}; int (*p)[2][3]=&m.a; return p[1][0][0];"),
            "out-of-bounds access",
        ),
        (
            program("int (*p)[3]=nullptr; {M m{};p=m.a;} return p[1][0];"),
            "object outside its lifetime",
        ),
        (
            program("M* p=new M{}; int (&r)[3]=p->a[1]; delete p; return r[0];"),
            "object outside its lifetime",
        ),
    ]
}

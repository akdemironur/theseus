// [dcl.array], [expr.new], [expr.delete]. Automatic first extents are
// constants. A new-expression evaluates its first bound at run time. Only
// the special empty case has a zero bound and it never indexes the result.
pub const SHAPES: u8 = 15;

pub(super) fn array(
    heap: bool,
    ty: &str,
    rows: u8,
    suffix: &str,
    init: &str,
) -> (String, &'static str) {
    if heap {
        (
            format!("int rows={rows}; {ty} (*v){suffix}=new {ty}[rows]{suffix}{init};"),
            "delete[] v;",
        )
    } else {
        let init = if init == "()" { "{}" } else { init };
        (format!("{ty} v[{rows}]{suffix}{init};"), "")
    }
}

use super::trace_check::{Event, Kind, checker};

// Independent observable words [dcl.init.aggr]/6–8, [except.ctor]/2–3,
// [class.dtor], [expr.delete]. Only a completed element may be destroyed.
// The failing element emits entry and failure, never completion.
fn expected(kind: u8, second_row: bool, generation: u8) -> Vec<Event> {
    use Kind::{Complete as C, Destroy as D, Enter as E, Fail as F};
    let word = match (kind, second_row) {
        (9, _) => &[
            (E, 1),
            (C, 1),
            (E, 2),
            (C, 2),
            (E, 3),
            (C, 3),
            (E, 4),
            (C, 4),
            (D, 4),
            (D, 3),
            (D, 2),
            (D, 1),
        ][..],
        (10 | 11, false) => &[(E, 1), (C, 1), (E, 2), (F, 2), (D, 1)],
        (10 | 11, true) => &[
            (E, 1),
            (C, 1),
            (E, 2),
            (C, 2),
            (E, 3),
            (C, 3),
            (E, 4),
            (F, 4),
            (D, 3),
            (D, 2),
            (D, 1),
        ],
        _ => unreachable!(),
    };
    word.iter()
        .map(|&(kind, slot)| Event {
            kind,
            slot,
            generation,
        })
        .collect()
}

fn trace(kind: u8, a: u8, k: u8, heap: bool, second_row: bool) -> (String, u8) {
    let generation = a + 1;
    let oracle = checker(&expected(kind, second_row, generation));
    let init = match (kind, second_row) {
        (9, _) | (10, true) => "{{{n,1},{n,2}},{{n,3},{n,4}}}",
        (10, false) => "{{{n,1},{n,2}}}",
        (11, false) => "{{{n,1}}}",
        (11, true) => "{{{n,1},{n,2}},{{n,3}}}",
        _ => unreachable!(),
    };
    // Only shape 11 enters the omitted initializer. It is always column
    // one. Column zero is live in that same row, and the throw prevents
    // any subsequent row from starting. Never step between rows via this.
    let default = if kind == 11 {
        "E():log((this-1)->log),id((this-1)->id+1) {
    log->push(0,id,epoch); log->push(2,id,epoch); throw code;
  }"
    } else {
        "E():log(nullptr),id(0) { throw 255; }"
    };
    let failure = if kind == 10 {
        let index = if second_row { 4 } else { 2 };
        format!("if(id=={index}) {{ log->push(2,id,epoch); throw code; }}")
    } else {
        String::new()
    };
    let (create, release) = array(heap, "E", 2, "[2]", init);
    let run = if kind == 9 {
        format!("{{ {create} {release} }} return n.accepted();")
    } else {
        format!(
            "try {{ {create} {release} }} catch(int x) {{ if(x!={k}) return 255; return n.accepted(); }} return 254;"
        )
    };
    (
        format!(
            "{oracle}
struct E {{
  Trace* log; int id; int code={k}; int epoch={generation};
  {default}
  E(Trace& n,int i):log(&n),id(i) {{
    log->push(0,id,epoch); {failure}
    log->push(1,id,epoch);
  }}
  ~E() {{ log->push(3,id,epoch); }}
}};
int main() {{ Trace n{{}}; {run} }}"
        ),
        1,
    )
}

// One slot, three attempts. The failed second construction is repaired
// before scope exit. Only the third object can receive automatic cleanup.
pub fn reuse() -> String {
    use Kind::{Complete as C, Destroy as D, Enter as E, Fail as F};
    let word = [
        (E, 1),
        (C, 1),
        (D, 1),
        (E, 2),
        (F, 2),
        (E, 3),
        (C, 3),
        (D, 3),
    ];
    let expected: Vec<_> = word
        .into_iter()
        .map(|(kind, generation)| Event {
            kind,
            slot: 1,
            generation,
        })
        .collect();
    let oracle = checker(&expected);
    format!(
        "#include <new>
{oracle}
struct X {{
  Trace* log; int generation;
  X(Trace* p,int g):log(p),generation(g) {{
    log->push(0,1,generation);
    if(g==2) {{ log->push(2,1,generation); throw 7; }}
    log->push(1,1,generation);
  }}
  ~X() {{ log->push(3,1,generation); }}
}};
int main() {{
  Trace obs{{}};
  {{
    X x(&obs,1);
    x.~X();
    try {{ ::new (&x) X(&obs,2); }}
    catch(int code) {{ ::new (&x) X(&obs,3); if(code!=7) return 0; }}
  }}
  return obs.accepted();
}}"
    )
}

// Full local second-row failure is a D21 strict diagnostic. Keep it out
// of the ordinary generator without skipping the Lean-side exact check.
pub fn exact_cross_row(kind: u8) -> String {
    assert!(matches!(kind, 10 | 11));
    trace(kind, 34, 0, false, true).0
}

pub fn local_array(kind: u8, a: u8, k: u8, heap: bool) -> (String, u8) {
    let rows = 2 + k % 3;
    let last = rows - 1;
    match kind {
        0 => {
            let init = format!("{{{{{a},1}},{{{k}}}}}");
            let (create, release) = array(heap, "int", rows, "[3]", &init);
            (
                format!(
                    "int main() {{ {create}
  int n=0;
  for(int i=0;i<{rows};++i) for(int j=0;j<3;++j) n+=v[i][j];
  {release} return n;
}}"
                ),
                a + k + 1,
            )
        }
        1 => {
            // Default initialization leaves scalar elements indeterminate.
            // Both reads below refer to the single element written by set.
            let (create, release) = array(heap, "int", rows, "[3]", "");
            (
                format!(
                    "void set(int (&row)[3],int n) {{ row[2]=n; }}
int main() {{ {create}
  int (&r)[3]=v[{last}]; set(r,{a}); r[2]+={k};
  int n=v[{last}][2]; {release} return n;
}}"
                ),
                a + k,
            )
        }
        2 => {
            let (create, release) = array(heap, "int", rows, "[2][3]", "()");
            (
                format!(
                    "int main() {{ {create}
  int (*q)[2][3]=v+{last}; (*q)[1][2]+={a}; v[0][0][0]+={k};
  if(q-v!={last} || v[0]+2!=v[1]) return 255;
  int n=v[{last}][1][2]+v[0][0][0]+v[0][1][2]; {release} return n;
}}"
                ),
                a + k,
            )
        }
        3 => {
            let (create, release) = array(heap, "int", rows, "[2]", "{}");
            (
                format!(
                    "int main() {{ {create}
  unsigned long token=reinterpret_cast<unsigned long>(&v[1]);
  int (*q)[2]=reinterpret_cast<int (*)[2]>(token);
  if(q!=v+1 || v[0]+2!=v[1]) return 255;
  (*q)[0]+={a}; q[0][1]={k}; int n=v[1][0]+v[1][1]; {release} return n;
}}"
                ),
                a + k,
            )
        }
        4 => {
            let (create, release) = array(heap, "int*", rows, "[2]", "{{&n}}");
            (
                format!(
                    "int main() {{ int n={a}; {create}
  if(v[0][1] || v[{last}][0]) return 255;
  v[{last}][1]=v[0][0]; *v[{last}][1]+={k}; {release} return n;
}}"
                ),
                a + k,
            )
        }
        5 => {
            // Initializer evaluation proceeds from the first row to the next.
            let init = "{{next(n),next(n)},{next(n)}}";
            let (create, release) = array(heap, "int", rows, "[2]", init);
            (
                format!(
                    "int next(int& n) {{ n+=1; return n; }}
int main() {{ int n={k}; {create}
  if(v[0][0]!={k}+1 || v[0][1]!={k}+2 || v[1][0]!={k}+3) return 255;
  n+={a}+v[1][1]; {release} return n;
}}"
                ),
                a + k + 3,
            )
        }
        6 => {
            let (create, release) = array(heap, "E", rows, "[2]", "()");
            (
                format!(
                    "struct E {{ int v; }};
int main() {{ {create}
  E& item=v[{last}][1]; item.v+={a}; v[0][0].v+={k};
  int n=v[0][0].v+v[{last}][1].v+v[1][0].v; {release} return n;
}}"
                ),
                a + k,
            )
        }
        7 => {
            let (create, release) = array(heap, "E", rows, "[2][2]", "");
            (
                format!(
                    "struct E {{ int n; E* self; E():n({k}),self(this){{}} ~E(){{}} }};
int main() {{ {create}
  int n={a};
  for(int i=0;i<{rows};++i) for(int j=0;j<2;++j) for(int c=0;c<2;++c) {{
    E& e=v[i][j][c]; if(e.self-v[i][j]!=c) return 255;
    n+=e.n;
  }}
  {release} return n;
}}"
                ),
                a + 4 * rows * k,
            )
        }
        8 => {
            let init = format!("{{{{{{{a}}}}},{{{{1}}}}}}");
            let (create, release) = array(heap, "E", rows, "[3]", &init);
            (
                format!(
                    "struct E {{ int n; E():n({k}){{}} E(int i):n(i){{}} }};
int main() {{ {create}
  int n=0;
  for(int i=0;i<{rows};++i) for(int j=0;j<3;++j) n+=v[i][j].n;
  {release} return n;
}}"
                ),
                a + 1 + (3 * rows - 2) * k,
            )
        }
        9..=11 => trace(kind, a, k, heap, heap),
        12 => {
            // Explicit cells borrow from the caller, omitted ones bind to
            // their own member. Both referents outlive every observation.
            let (create, release) = array(heap, "E", rows, "[2]", "{{{n}},{{n}}}");
            (
                format!(
                    "struct E {{
  int own; int& ref;
  E():own({k}),ref(own){{}}
  E(int& x):own(0),ref(x){{}}
}};
int main() {{ int n={a}; {create}
  ++v[0][0].ref; v[1][0].ref+=v[1][1].ref; ++v[0][1].ref;
  n+=v[0][1].own; {release} return n;
}}"
                ),
                a + 2 * k + 2,
            )
        }
        13 => {
            // The bound may evaluate to zero only in a new-expression.
            // No constructor should run. The returned pointer can be deleted.
            let suffix = if heap { "[2][3]" } else { "[3]" };
            (
                format!(
                    "struct E {{ E(){{throw 1;}} ~E(){{}} }};
int main() {{
  int n={k}; n-={k};
  try {{ E (*v){suffix}=new E[n]{suffix}; delete[] v; }}
  catch(int) {{ return 255; }}
  return {a}+{k};
}}"
                ),
                a + k,
            )
        }
        14 => {
            let init = if heap {
                format!("using A=int[3];const int& r=A{{0,{a},{k}}}[1];return r+{k};")
            } else {
                format!("const int (&r)[3]={{{a},{k}}};return r[0]+r[1]+r[2];")
            };
            (format!("int main(){{{init}}}"), a + k)
        }
        _ => unreachable!(),
    }
}

pub fn invalid() -> Vec<(String, &'static str)> {
    let main = |body: &str| format!("int main(){{{body}}}");
    vec![
        (
            main("int a[2][2];a[1][1]=1;return a[0][1];"),
            "indeterminate",
        ),
        (
            main("int n=2;auto p=new int[n][2];return p[1][1];"),
            "indeterminate",
        ),
        (
            main("int n=0;auto p=new int[n][2]{};return p[0][0];"),
            "out-of-bounds access",
        ),
        (
            main("int n=2;auto p=new int[n][2]{};delete[] (p+1);return 0;"),
            "delete of interior pointer",
        ),
        (
            main("int n=2;auto p=new int[n][2]{};delete[] &p[0][0];return 0;"),
            "mismatched or invalid delete",
        ),
        (
            main("int n=2;auto p=new int[n][2]{};delete[] p;return p[1][0];"),
            "outside its lifetime",
        ),
        (
            main("int* p=nullptr;{int a[2][2]{};p=a[1];}return *p;"),
            "outside its lifetime",
        ),
    ]
}

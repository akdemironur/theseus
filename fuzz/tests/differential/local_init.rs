// N4861 [basic.life]/1, [dcl.init]/7, [basic.indet]/1–2, [dcl.init.aggr].
// An address can be taken before a scalar receives its first value.
// Defined cases read only initialized scalars and array elements.
// Keep the original domain stable for D23's seed and iteration.
pub const ORIGINAL_SHAPES: u8 = 16;
pub const SHAPES: u8 = 26;
pub const FIRST_WRITES: u8 = SHAPES - ORIGINAL_SHAPES;

fn body(code: &str, result: u8) -> (String, u8) {
    (format!("int main() {{ {code} }}"), result)
}

pub fn local_init(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    let b = u8::from(flag);
    match kind {
        0 => {
            let (param, target, arg) = if flag {
                ("int& x", "x", "v")
            } else {
                ("int* x", "*x", "&v")
            };
            (
                format!(
                    "void store({param},int n) {{ {target}=n; }}
int main() {{ int v; store({arg},{a}); return v+{k}; }}"
                ),
                a + k,
            )
        }
        1 => body(
            &format!(
                "bool choose; unsigned n; choose={flag};
  if(choose) n={a}u; else n={k}u;
  return n+1u;"
            ),
            if flag { a + 1 } else { k + 1 },
        ),
        2 => {
            let (ty, half) = if flag {
                ("float", "0.5f")
            } else {
                ("double", "0.5")
            };
            // These integers, their sum, and 0.5 are exact in both formats.
            body(
                &format!(
                    "{ty} x; long n; x={a}; n={k}; x+={half};
  return static_cast<int>(x+n);"
                ),
                a + k,
            )
        }
        3 => {
            let (set, use_ptr) = if flag {
                ("int*& r=p; r=&x;", "r")
            } else {
                ("p=&x;", "p")
            };
            body(
                &format!("int* p; int x; {set} *{use_ptr}={a}; x+={k}; return *p;"),
                a + k,
            )
        }
        4 => {
            let len = 2 + k;
            let index = if flag { "i" } else { "last-i" };
            body(
                &format!(
                    "int v[{len}]; int last={len}-1;
  for(int i=0;i<{len};++i) v[{index}]={a}+i;
  return v[0]+v[last];"
                ),
                2 * a + len - 1,
            )
        }
        5 => {
            // Only the selected cell is written or read.
            let idx = (k + b) % 4;
            (
                format!(
                    "void set(int (&xs)[4],int i,int n){{xs[i]=n;}}
int main(){{int v[4]; set(v,{idx},{a}); int& r=v[{idx}]; r+={k}; return v[{idx}];}}"
                ),
                a + k,
            )
        }
        6 => {
            let selected = if flag { 3 } else { 0 };
            body(
                &format!(
                    "int* cell[4]; int x,y; cell[0]=&x; cell[3]=&y;
  *cell[0]={a}; *cell[3]={k}; ++*cell[{selected}]; return x+y;"
                ),
                a + k + 1,
            )
        }
        7 => {
            // A skipped iteration never observes its uninitialized local.
            let count = k + 1;
            let total = (0..count).filter(|i| i % 2 != b).sum::<u8>();
            body(
                &format!(
                    "int n={a};
  for(int i=0;i<{count};++i) {{
    int v; if(i%2=={b}) continue;
    v=i; n+=v;
  }}
  return n;"
                ),
                a + total,
            )
        }
        8 => {
            let decl = if flag { "v[4]" } else { "v[]" };
            body(
                &format!(
                    "int {decl}={{{a},v[0]+{k},v[1]+1,v[2]+v[0]}};
  return v[1]+v[3];"
                ),
                3 * a + 2 * k + 1,
            )
        }
        9 => {
            let delta = k + b;
            (
                format!(
                    "int add(int& n,int d) {{n+=d; return n+1;}}
int main() {{
  int v[4]={{{a},add(v[0],{delta}),v[1]+v[0]}};
  return v[0]+v[2]+v[3];
}}"
                ),
                3 * (a + delta) + 1,
            )
        }
        10 => body(
            &format!(
                "int x={a}; int* refs[3]={{&x,refs[0],refs[{b}]}};
  *refs[2]+={k}; return *refs[1];"
            ),
            a + k,
        ),
        11 => {
            let decl = if flag { "v[2][3]" } else { "v[][3]" };
            body(
                &format!(
                    "int {decl}={{{{{a},v[0][0]+{k}}},{{v[0][1]+1,v[0][2]+v[1][0]}}}};
  return v[1][0]+v[1][1]+v[1][2];"
                ),
                2 * (a + k + 1),
            )
        }
        12 => {
            let step = k + b;
            (
                format!(
                    "struct E {{
  int n; E* self;
  E(int x):n(x),self(this){{}}
  ~E(){{}}
}};
int main() {{
  E v[3]{{{{{a}}},{{v[0].n+{step}}},{{v[1].self->n+1}}}};
  if(v[2].self!=v+2) return 255;
  return v[0].n+v[2].n;
}}"
                ),
                2 * a + step + 1,
            )
        }
        13 => {
            let ctor = if flag { "E(int x):n(x){}" } else { "" };
            (
                format!(
                    "struct E{{int n; {ctor}}};
int main(){{
  E v[2][2]{{{{{{{a}}},{{v[0][0].n+1}}}},{{{{v[0][1].n+{k}}},{{v[1][0].n+1}}}}}};
  return v[0][0].n+v[1][1].n;
}}"
                ),
                2 * a + k + 2,
            )
        }
        14 => {
            // The final initializer observes the element just constructed,
            // including any effect of the selected copy or move constructor.
            let arg = if flag {
                "static_cast<E&&>(v[0])"
            } else {
                "v[0]"
            };
            let old = if flag { 0 } else { a };
            (
                format!(
                    "struct E {{
  int n;
  E(int x):n(x){{}}
  E(const E& e):n(e.n+1){{}}
  E(E&& e):n(e.n+2){{e.n=0;}}
}};
int main() {{
  E v[3]{{{{{a}}},{arg},{{v[1].n+{k}}}}};
  return v[0].n+v[2].n;
}}"
                ),
                old + a + 1 + b + k,
            )
        }
        15 => {
            use super::trace_check::{Event, Kind, checker};
            let step = k + b;
            // Identity is independent of payload. The two middle values
            // coincide at step zero, but these are still distinct lifetimes.
            let event = |kind, slot| Event {
                kind,
                slot,
                generation: 1,
            };
            let expected = (0..4)
                .flat_map(|i| [event(Kind::Enter, i), event(Kind::Complete, i)])
                .chain((0..4).rev().map(|i| event(Kind::Destroy, i)))
                .collect::<Vec<_>>();
            let check = checker(&expected);
            let [first, second, third, fourth] = [a, a + 1, a + 1 + step, a + 2 + step];
            (
                format!(
                    "{check}
struct E {{
  Trace& out; int slot; int& observed; int n;
  E(Trace& log,int id,int& value,int x):out(log),slot(id),observed(value),n(x){{
    out.push(0,slot,1);
    out.push(1,slot,1);
  }}
  ~E(){{observed=n; out.push(3,slot,1);}}
}};
int main() {{
  Trace trace{{}};
  int seen[4]{{-1,-1,-1,-1}};
  {{ E v[2][2]{{{{{{trace,0,seen[0],{a}}},{{trace,1,seen[1],v[0][0].n+1}}}},
                {{{{trace,2,seen[2],v[0][1].n+{step}}},{{trace,3,seen[3],v[1][0].n+1}}}}}}; }}
  if(seen[0]!={first} || seen[1]!={second} || seen[2]!={third} || seen[3]!={fourth}) return 0;
  return trace.accepted();
}}"
                ),
                1,
            )
        }
        // The high bit distinguishes unsigned long from a 32-bit store.
        16 => body(
            &format!(
                "unsigned long v; unsigned long zero{{}}; unsigned long& r=v;
  r=4294967296ul+{a}ul;
  if(zero!=0ul || v<4294967296ul) return 255;
  return static_cast<int>(v-4294967296ul)+{k}+{b};"
            ),
            a + k + b,
        ),
        17 => body(
            &format!(
                "bool v; bool zero{{}}; bool* p=&v; *p={flag};
  if(zero) return 255;
  return v ? {a}+1 : {k}+1;"
            ),
            if flag { a + 1 } else { k + 1 },
        ),
        18 => {
            let (ty, suffix) = if flag { ("float", "f") } else { ("double", "") };
            body(
                &format!(
                    "{ty} v; {ty} zero{{}}; {ty}& r=v; r={a}.5{suffix};
  if(zero!=0) return 255;
  return static_cast<int>(v*2)+{k};"
                ),
                2 * a + 1 + k,
            )
        }
        19 => body(
            &format!(
                "int x={a}; int y={k}; int* p; p=&x;
  try {{ int* p; if({flag}) {{ p=&y; ++*p; }} throw 1; }}
  catch(int n) {{ *p+=n; }}
  return p==&x ? x+y : 255;"
            ),
            a + k + b + 1,
        ),
        // Write through a pointer to one cell. Only the empty-list form
        // permits inspecting the selected cell and its neighbor beforehand.
        20..=23 => {
            let i = (a + k) % 3;
            let j = (i + 1) % 3;
            let (ty, zero, write, read, expected) = match kind {
                20 => (
                    "unsigned long",
                    "0ul",
                    format!("*p=4294967296ul+{a}ul;"),
                    format!(
                        "v[{i}]<4294967296ul ? 255 : static_cast<int>(v[{i}]-4294967296ul)+{k}"
                    ),
                    a + k,
                ),
                21 => (
                    "bool",
                    "false",
                    format!("*p={};", a > k),
                    format!("v[{i}] ? {a} : {k}"),
                    a.max(k),
                ),
                22 => {
                    let ty = if a.is_multiple_of(2) {
                        "float"
                    } else {
                        "double"
                    };
                    (
                        ty,
                        "0",
                        format!("*p={a}.5;"),
                        format!("static_cast<int>(v[{i}]*2)+{k}"),
                        2 * a + 1 + k,
                    )
                }
                23 => (
                    "int*",
                    "nullptr",
                    format!("int x={a}; *p=&x; *v[{i}]+={k};"),
                    format!("v[{i}]==&x ? x : 255"),
                    a + k,
                ),
                _ => unreachable!(),
            };
            let init = if flag {
                format!("{{}}; if(v[{i}]!={zero} || v[{j}]!={zero}) return 255;")
            } else {
                ";".to_string()
            };
            body(
                &format!("{ty} v[3]{init}\n  {ty}* p=&v[{i}]; {write} return {read};"),
                expected,
            )
        }
        // After unwinding, the handler must see the outer binding. Only
        // the indicated cell of each shadowing array has been written.
        24 => body(
            &format!(
                "unsigned long v[2]; v[{b}]={a}ul;
  try {{ unsigned long v[2]; v[{b}]={k}ul; throw static_cast<int>(v[{b}]); }}
  catch(int n) {{ v[{b}]+=n; }}
  return static_cast<int>(v[{b}]);"
            ),
            a + k,
        ),
        25 => body(
            &format!(
                "unsigned v[2]; unsigned n;
  try {{ unsigned v[2]; v[{b}]={k}u; throw static_cast<int>(v[{b}]); }}
  catch(int code) {{ unsigned n; n=code; v[{b}]=n; }}
  n={a}u; return static_cast<int>(v[{b}]+n);"
            ),
            a + k,
        ),
        _ => unreachable!(),
    }
}

// Only the Lean CLI sees these sources. A scalar that has been default-
// initialized can be written, but reading its indeterminate value is UB.
// During list initialization an element whose turn has not arrived cannot
// yet be accessed, even through a pointer or reference to its storage.
pub fn invalid() -> Vec<(String, &'static str)> {
    let main = |body: &str| format!("int main(){{{body}}}");
    let early = "outside its lifetime";
    vec![
        (main("int n; int& r=n; return r;"), "indeterminate"),
        (main("int* p; return p==nullptr;"), "indeterminate"),
        (main("int v[3]; v[1]=3; return v[0];"), "indeterminate"),
        (main("int v[2]{v[1],3}; return v[0];"), early),
        (main("int v[2]{v[0]=1,3}; return v[0];"), early),
        (
            "int set(int& x){x=1;return 2;} int main(){int v[2]{set(v[1]),3};return v[0];}".into(),
            early,
        ),
        (
            "int set(int* p){*p=1;return 2;} int main(){int v[2][2]{{set(&v[1][1])},{3,4}};return v[0][0];}".into(),
            early,
        ),
        (
            "struct E{int n;}; int main(){E v[2]{{v[1].n},{3}};return v[0].n;}".into(),
            early,
        ),
        (main("unsigned long n; return n==0ul;"), "indeterminate"),
        (main("bool n; return n ? 1 : 0;"), "indeterminate"),
        (main("float n; return static_cast<int>(n);"), "indeterminate"),
        (main("double n; double& r=n; return r==0;"), "indeterminate"),
        (main("unsigned long v[2]; v[0]=7; return v[1]==0;"), "indeterminate"),
        (main("bool v[2]; v[1]=false; return v[0];"), "indeterminate"),
        (main("float v[2]; v[0]=1; return v[1]==0;"), "indeterminate"),
        (main("double v[2]; double* p=&v[1]; return *p==0;"), "indeterminate"),
        (main("int* v[2]; v[1]=nullptr; return v[0]==nullptr;"), "indeterminate"),
        (
            main("unsigned long v[2]; try { unsigned long v[2]; v[0]=1; throw 1; }
  catch(int) {} return v[0]==1;"),
            "indeterminate",
        ),
    ]
}

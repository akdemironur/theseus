// [dcl.init], [dcl.init.aggr]. An address can be taken before a scalar
// receives its first value. Every read below follows a store, including
// reads by a later initializer of an earlier array element.
pub const SHAPES: u8 = 16;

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
            let step = k + b;
            let digits = [a, a + 1, a + 1 + step, a + 2 + step];
            let log = digits
                .iter()
                .rev()
                .fold(0u32, |n, &x| (7 * n + u32::from(x)) % 251);
            (
                format!(
                    "struct E {{
  int& out; int n;
  E(int& log,int x):out(log),n(x){{}}
  ~E(){{out=(7*out+n)%251;}}
}};
int main() {{
  int n=0;
  {{ E v[2][2]{{{{{{n,{a}}},{{n,v[0][0].n+1}}}},
                {{{{n,v[0][1].n+{step}}},{{n,v[1][0].n+1}}}}}}; }}
  return n;
}}"
                ),
                log as u8,
            )
        }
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
    ]
}

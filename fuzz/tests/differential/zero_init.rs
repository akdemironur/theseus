// N4861 [dcl.init]/6-8. Value-initializing an owner whose default constructor
// is not user-provided first zeroes its subobjects, even when one of those
// subobjects will later run a user-provided default constructor.
pub const SHAPES: u8 = 14;

// All observations precede deletion. The last argument is the mathematical
// result for a <= 63 and k <= 8, always below 256.
fn owner(types: &str, body: &str, heap: bool, result: u8) -> (String, u8) {
    let (create, release) = if heap {
        ("O* p=new O(); O& x=*p;", "delete p;")
    } else {
        ("O x=O();", "")
    };
    (
        format!("{types}\nint main() {{ {create} {body} {release} return n; }}"),
        result,
    )
}

pub fn value_initialization(kind: u8, a: u8, k: u8, heap: bool) -> (String, u8) {
    let count = 2 + k % 3;
    let last = count - 1;
    match kind {
        0 => owner(
            "struct R{int v;}; struct O{R r; int tail;};",
            &format!("x.r.v+={a}; x.tail+={k}; int n=x.r.v+x.tail;"),
            heap,
            a + k,
        ),
        1 => owner(
            &format!("struct R{{int v;}}; struct I{{R rows[{count}];}}; struct O{{I inner;}};"),
            &format!(
                "x.inner.rows[{last}].v+={a}; int n=x.inner.rows[0].v+x.inner.rows[{last}].v+{k};"
            ),
            heap,
            a + k,
        ),
        2 => owner(
            &format!("struct R{{int v,seen; R():seen(v+{a}){{v+={k};}}}}; struct O{{R rows[2];}};"),
            "int n=x.rows[0].seen+x.rows[1].seen+x.rows[0].v+x.rows[1].v;",
            heap,
            2 * (a + k),
        ),
        3 => {
            // An explicitly defaulted constructor on its first declaration
            // still permits the preliminary zero-initialization.
            let (init, release) = if heap {
                ("O* p=new O{}; O& x=*p;", "delete p;")
            } else {
                ("O x{};", "")
            };
            (
                format!(
                    "struct R{{int v; int tag={a};}};
struct O{{R rows[2]; int tail=rows[1].v+rows[0].tag+{k}; O()=default;}};
int main(){{ {init} int n=x.tail+x.rows[0].v+x.rows[1].tag; {release} return n; }}"
                ),
                2 * a + k,
            )
        }
        4 => owner(
            &format!(
                "struct B{{int v;}}; struct L:B{{L(){{v+={a};}}}}; struct R:B{{R(){{v+={k};}}}};
struct O:L,R{{int z;}};"
            ),
            "L& l=x; R& r=x; B& b=l; B& c=r; int n=&b==&c ? 255 : b.v+c.v+x.z;",
            heap,
            a + k,
        ),
        5 => owner(
            &format!(
                "struct B{{int v; B(){{++v;}}}};
struct L:virtual B{{L(){{v+={a};}}}}; struct R:virtual B{{R(){{v+={k};}}}};
struct O:L,R{{}};"
            ),
            "L& l=x; R& r=x; B& b=l; B& c=r; int n=&b==&c ? b.v+c.v : 255;",
            heap,
            2 * (1 + a + k),
        ),
        6 => owner(
            &format!(
                "struct R{{int v; int& alias; R():alias(v){{alias+={a};}}}};
struct O{{R r[2];}};"
            ),
            &format!("x.r[1].alias+={k}; int n=x.r[0].alias+x.r[1].v;"),
            heap,
            2 * a + k,
        ),
        7 => owner(
            "struct R{int* p; int* ps[2]; float f; double d; bool b; unsigned u;}; struct O{R r;};",
            &format!(
                "int n=(!x.r.p && !x.r.ps[1] && !x.r.b && x.r.u==0u &&
__builtin_bit_cast(unsigned int,x.r.f)==0u && __builtin_bit_cast(unsigned long,x.r.d)==0ul)
? {a}+{k} : 255;"
            ),
            heap,
            a + k,
        ),
        8 => {
            let (init, release) = if heap {
                ("O* xs=new O[2]();", "delete[] xs;")
            } else {
                ("O xs[2]={O(),O()};", "")
            };
            (
                format!(
                    "struct R{{int v; R(){{v+={a};}}}}; struct O{{R r[2];}};
int main(){{ {init} xs[0].r[1].v+={k};
  int n=xs[0].r[1].v+xs[1].r[1].v; {release} return n; }}"
                ),
                2 * a + k,
            )
        }
        9 => {
            let (init, release) = if heap {
                ("O* p=new O(); O& x=*p;", "delete p;")
            } else {
                ("O x=O();", "")
            };
            (
                format!(
                    "struct R{{int v; int* out; R(){{v+={k};}} ~R(){{if(out)*out+=v;}}}};
struct I{{R r[3];}}; struct O{{I inner;}};
int main(){{ int n={a}; {{ {init} x.inner.r[0].out=&n; x.inner.r[2].out=&n; {release} }}
  return n; }}"
                ),
                a + 2 * k,
            )
        }
        10 => {
            // The owner has a user-provided constructor. Only its explicit
            // empty member initializers request value-initialization.
            let (init, release) = if heap {
                ("O* p=new O; O& x=*p;", "delete p;")
            } else {
                ("O x;", "")
            };
            (
                format!(
                    "struct R{{int v;}}; struct I{{R r[2];}};
struct O{{I one; I many[2]; O():one(),many(){{}}}};
int main(){{ {init} x.one.r[1].v+={a}; x.many[1].r[0].v+={k};
  int n=x.one.r[1].v+x.many[1].r[0].v; {release} return n; }}"
                ),
                a + k,
            )
        }
        11 => {
            // Ordinary default initialization is valid when all observed
            // scalar subobjects are assigned before their first read.
            let (init, release) = if heap {
                ("O* p=new O; O& x=*p;", "delete p;")
            } else {
                ("O x;", "")
            };
            (
                format!(
                    "struct R{{int v;}}; struct O{{R r[{count}];}};
int main(){{ {init} x.r[0].v={a}; x.r[{last}].v={k};
  int n=x.r[0].v+x.r[{last}].v; {release} return n; }}"
                ),
                a + k,
            )
        }
        12 | 13 => {
            // The same-type prvalue initializes its final destination despite
            // the cleanup marker attached by Clang to a nontrivial destructor.
            let (field, read) = if kind == 12 {
                ("R r=R();", "x.r.v")
            } else {
                ("R rows[2]{R(), (0,R())};", "x.rows[0].v+x.rows[1].v")
            };
            owner(
                &format!("struct R{{int v; R(){{v+={a};}} ~R(){{}}}}; struct O{{{field}}};"),
                &format!("int n={read}+{k};"),
                heap,
                (if kind == 12 { a } else { 2 * a }) + k,
            )
        }
        _ => unreachable!(),
    }
}

// Deliberate indeterminate reads are diagnostics only, never native oracles.
pub fn invalid() -> Vec<(String, &'static str)> {
    [
        "struct R{int v;}; struct O{R r;}; int main(){O x;return x.r.v;}",
        "struct R{int v;}; struct O{R r[2];}; int main(){O* p=new O[2];return p[1].r[0].v;}",
        "struct R{int v;}; struct O{R r;O(){}}; int main(){O x=O();return x.r.v;}",
        "struct B{int v;}; struct O:B{}; int main(){O x;return x.v;}",
        "struct B{int v;}; struct L:virtual B{}; struct R:virtual B{}; struct O:L,R{}; int main(){O x;return x.v;}",
        "struct Temp{int v;}; struct R{int n;R(){Temp t;n=t.v;}}; struct O{R r;}; int main(){O x=O();return x.r.n;}",
    ]
    .map(|s| (s.into(), "read of indeterminate value"))
    .into()
}

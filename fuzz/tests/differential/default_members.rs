// N4861 [class.base.init]/9-13 and [dcl.init]/6-8. A default member
// initializer can read earlier subobjects and can change their values.
// Each source observes the result after construction or after cleanup.
pub const SHAPES: u8 = 12;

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

// In both cases the trace starts 1,2,3 and ends 2,1. In one case the
// failing expression initializes a scalar after two complete records. In
// the other it constructs the second element of a member array.
fn unwind(array: bool, a: u8, k: u8, heap: bool) -> (String, u8) {
    let (fields, fail) = if array {
        ("G items[2]={{log,2},{log,3}};", "if(id==3)throw 3;")
    } else {
        ("G second{log,2}; int last=stop(log);", "")
    };
    let attempt = if heap {
        "O* p=new O(n); delete p;"
    } else {
        "O x(n);"
    };
    let expected = [1, 2, 3, 2, 1].iter().fold(u32::from(a), |n, d| 4 * n + d);
    (
        format!(
            "int stop(int& n){{n=4*n+3; throw 3;}}
struct G{{
  int& out; int id;
  G(int& n,int i):out(n),id(i){{out=4*out+id; {fail}}}
  ~G(){{out=4*out+id;}}
}};
struct O{{
  int& log; G first{{log,1}}; {fields}
  O(int& n):log(n){{}} ~O(){{log+=17;}}
}};
int main(){{
  int n={a};
  try{{ {attempt} }}catch(int code){{return (n+code+{k})%251;}}
  return 255;
}}"
        ),
        ((expected + 3 + u32::from(k)) % 251) as u8,
    )
}

pub fn defaults(kind: u8, a: u8, k: u8, heap: bool) -> (String, u8) {
    match kind {
        0 => owner(
            &format!(
                "struct R{{int v; int seen=v+{a}; int after=(v+={k});}}; struct O{{R rows[2];}};"
            ),
            "int n=x.rows[0].seen+x.rows[1].seen+x.rows[0].v+x.rows[1].v;",
            heap,
            2 * (a + k),
        ),
        1 => owner(
            &format!(
                "struct B{{int v;}}; struct L:B{{int left=(v+={a});}};
struct R:B{{int right=(v+={k});}}; struct O:L,R{{int z;}};"
            ),
            "L& l=x; R& r=x; B& b=l; B& c=r; int n=&b==&c ? 255 : b.v+c.v+x.z;",
            heap,
            a + k,
        ),
        2 => owner(
            &format!(
                "struct B{{int v; int once=++v;}};
struct L:virtual B{{int left=(v+={a});}}; struct R:virtual B{{int right=(v+={k});}};
struct O:L,R{{}};"
            ),
            "L& l=x; R& r=x; B& b=l; B& c=r; int n=&b==&c ? b.v+c.v : 255;",
            heap,
            2 * (1 + a + k),
        ),
        3 => owner(
            &format!(
                "struct R{{int v; int& alias=v; int after=(alias+={a});}}; struct O{{R r[2];}};"
            ),
            &format!("x.r[1].alias+={k}; int n=x.r[0].alias+x.r[1].v;"),
            heap,
            2 * a + k,
        ),
        4 => {
            let (init, release) = if heap {
                ("O* xs=new O[2]();", "delete[] xs;")
            } else {
                ("O xs[2]={O(),O()};", "")
            };
            (
                format!(
                    "struct R{{int v; int after=(v+={a});}}; struct O{{R r[2];}};
int main(){{ {init} xs[0].r[1].v+={k};
  int n=xs[0].r[1].v+xs[1].r[1].v; {release} return n; }}"
                ),
                2 * a + k,
            )
        }
        5 => {
            let (init, release) = if heap {
                ("O* p=new O(); O& x=*p;", "delete p;")
            } else {
                ("O x=O();", "")
            };
            (
                format!(
                    "struct R{{int v; int* out; int after=(v+={k}); ~R(){{if(out)*out+=v;}}}};
struct I{{R r[3];}}; struct O{{I inner;}};
int main(){{ int n={a}; {{ {init} x.inner.r[0].out=&n; x.inner.r[2].out=&n; {release} }}
  return n; }}"
                ),
                a + 2 * k,
            )
        }
        // A mem-initializer suppresses all effects of the overridden default.
        6 => owner(
            &format!(
                "int fail(){{throw 17;}}
struct O{{int v=fail(); int tag=v+{k}; O():v({a}){{}}}};"
            ),
            "int n=x.v+x.tag;",
            heap,
            2 * a + k,
        ),
        7 | 11 => unwind(kind == 11, a, k, heap),
        8 => {
            // The explicit aggregate prefix belongs to the caller. The rest
            // uses the new object's fields, including an omitted array slot.
            let (init, release) = if heap {
                (format!("O* p=new O{{{{{a}}}}}; O& x=*p;"), "delete p;")
            } else {
                (format!("O x{{{{{a}}}}};"), "")
            };
            (
                format!(
                    "struct R{{int v;}};
struct O{{R r; int b=r.v+{k}; int slots[3]{{r.v,b}}; int total=slots[0]+slots[1]+slots[2];}};
int main(){{ {init} int n=x.total; {release} return n; }}"
                ),
                2 * a + k,
            )
        }
        9 => {
            // The implicit copy copies the reference, scalar and array. It
            // must not reevaluate ++counter [class.copy.ctor]/14.
            let (init, release) = if heap {
                ("O* p=new O(src); O& copy=*p;", "delete p;")
            } else {
                ("O copy=src;", "")
            };
            (
                format!(
                    "struct O{{
  int& counter; int first=++counter; int slots[2]{{first,first+{k}}};
  O(int& c):counter(c){{}}
}};
int main(){{ int n={a}; O src(n); {init}
  ++copy.slots[1]; int result=n+src.slots[1]+copy.slots[1]; {release} return result; }}"
                ),
                3 * a + 2 * k + 4,
            )
        }
        10 => {
            let (init, release) = if heap {
                ("O* p=new O(n); O& x=*p;", "delete p;")
            } else {
                ("O x(n);", "")
            };
            (
                format!(
                    "int next(int& n){{return ++n;}}
struct O{{
  int& counter; int slots[2]{{next(counter),next(counter)}}; int last=next(counter);
  O(int& c):counter(c),slots{{{k},slots[0]+1}}{{}}
}};
int main(){{int n={a}; {init}
  int result=n+x.last+x.slots[0]+x.slots[1]; {release} return result; }}"
                ),
                2 * a + 2 * k + 3,
            )
        }
        _ => unreachable!(),
    }
}

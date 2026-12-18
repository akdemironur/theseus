// C arrays stored inside complete objects. These values stay well within
// signed int: at most eight base-five digits after an initial value <= 63.
pub const SHAPES: u8 = 12;

fn append(initial: u32, digits: &[u32]) -> u32 {
    digits.iter().fold(initial, |s, d| 5 * s + d)
}

fn ordered(initial: u8, k: u8, heap: bool) -> (String, u8) {
    let step = k + 1;
    let owner = if heap {
        "Owner* p=new Owner(n); delete p;"
    } else {
        "{ Owner o(n); }"
    };
    let trace = append(u32::from(initial), &[1, 2, 3, 4]);
    let expected = append(trace + u32::from(step), &[4, 3, 2, 1]);
    (
        format!(
            "struct E {{
  int& x; int digit;
  E(int& n,int d):x(n),digit(d) {{ x=5*x+digit; }}
  ~E() {{ x=5*x+digit; }}
}};
struct Owner {{
  E before; E items[2]; E after;
  Owner(int& n):after(n,4),items{{{{n,2}},{{n,3}}}},before(n,1) {{}}
  ~Owner() {{ before.x+={step}; }}
}};
int main() {{ int n={initial}; {owner} return n%251; }}"
        ),
        (expected % 251) as u8,
    )
}

// The failed element's constructor runs, but its destructor does not. A
// completed child of that element still needs cleanup [except.ctor].
fn unwind(kind: u8, initial: u8, code: u8, heap: bool) -> (String, u8) {
    let (nested, ty, init, after, events): (&str, &str, &str, &str, &[u32]) = match kind {
        7 => ("", "E items[2];", "", "false", &[1, 1]),
        8 => (
            "",
            "E items[3];",
            "items{{n,2,false},{n,3,false}},",
            "false",
            &[1, 2, 3, 3, 2, 1],
        ),
        9 => (
            "",
            "E items[2];",
            "items{{n,2,false},{n,3,true}},",
            "false",
            &[1, 2, 3, 2, 1],
        ),
        10 => (
            "",
            "E items[2];",
            "items{{n,2,false},{n,3,false}},",
            "true",
            &[1, 2, 3, 4, 3, 2, 1],
        ),
        11 => (
            "struct Item {
  E leaf;
  Item(int& n,int d,bool fail):leaf(n,d,false) { if(fail) throw 5; }
  ~Item() { leaf.p[0]=5*leaf.p[0]+4; }
};",
            "Item items[2];",
            "items{{n,2,false},{n,3,true}},",
            "false",
            &[1, 2, 3, 3, 4, 2, 1],
        ),
        _ => unreachable!(),
    };
    let attempt = if heap {
        "Owner* p=new Owner(n); delete p;"
    } else {
        "Owner o(n);"
    };
    let payload = if kind == 11 { 5 } else { code };
    let source = format!(
        "struct E {{
  int* p; int digit;
  E():p(nullptr),digit(0) {{ throw {code}; }}
  E(int& n,int d,bool fail):p(&n),digit(d) {{ *p=5*(*p)+digit; if(fail) throw {code}; }}
  ~E() {{ *p=5*(*p)+digit; }}
}};
{nested}
struct Owner {{
  E before; {ty} E after;
  Owner(int& n):before(n,1,false),{init}after(n,4,{after}) {{}}
  ~Owner() {{ *before.p+=37; }}
}};
int main() {{
  int n={initial};
  try {{ {attempt} }} catch(int x) {{ return (n+x)%251; }}
  return 255;
}}"
    );
    (
        source,
        ((append(u32::from(initial), events) + u32::from(payload)) % 251) as u8,
    )
}

pub fn member_array(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    match kind {
        0 => {
            let i = k % 3;
            (
                format!(
                    "struct Owner {{ int before; int xs[3]; int after; }};
int main() {{
  Owner o{{3,{{{a},{k}}},4}}; int* p=o.xs; int& r=o.xs[{i}];
  if(p+{i}!=&r || (p+3)-p!=3) return 255;
  ++r; return o.before+p[0]+p[1]+p[2]+o.after;
}}"
                ),
                a + k + 8,
            )
        }
        1 => (
            format!(
                "struct Owner {{
  int xs[3]; int after;
  Owner(int n):xs{{n,xs[0]+{k}}},after(xs[0]+xs[1]) {{ xs[2]=1; }}
}};
int main() {{ Owner o({a}); return o.after+o.xs[2]; }}"
            ),
            2 * a + k + 1,
        ),
        2 => (
            format!(
                "struct Owner {{ int xs[3]={{{a},{k}}}; int after=xs[0]+xs[1]; }};
int main() {{
  Owner source; Owner copy(source);
  if (&source.xs[0]==&copy.xs[0]) return 255;
  ++copy.xs[0]; return source.xs[0]+copy.xs[0]+copy.xs[1]+copy.xs[2]+source.after;
}}"
            ),
            3 * a + 2 * k + 1,
        ),
        3 => (
            format!(
                "struct E {{
  int v; E(int n):v(n) {{}}
  E(const E& e):v(e.v+1) {{}}
  E(E&& e):v(e.v+2) {{ e.v=0; }}
  ~E() {{}}
}};
struct Owner {{ E xs[2]; Owner(int n):xs{{{{n}},{{{k}}}}} {{}} }};
int main() {{
  Owner a({a}); Owner b(a); Owner c(static_cast<Owner&&>(a));
  return a.xs[0].v+a.xs[1].v+b.xs[0].v+b.xs[1].v+c.xs[0].v+c.xs[1].v;
}}"
            ),
            2 * (a + k) + 6,
        ),
        4 => ordered(a, k, flag),
        5 => {
            let step = u32::from(k) + 1;
            let trace = append(u32::from(a), &[1, 2]);
            let result = append(append(trace + step, &[2]) + step, &[1]);
            (
                format!(
                    "struct Leaf {{
  int& x; int d; Leaf(int& n,int v):x(n),d(v) {{ x=5*x+d; }}
  ~Leaf() {{ x=5*x+d; }}
}};
struct Item {{
  Leaf leaf; Item(int& n,int d):leaf(n,d) {{}}
  ~Item() {{ leaf.x+={step}; }}
}};
struct Owner {{ Item xs[2]; }};
int main() {{ int n={a}; {{ Owner o{{{{{{n,1}},{{n,2}}}}}}; }} return n%251; }}"
                ),
                (result % 251) as u8,
            )
        }
        6 => {
            let before = append(u32::from(a), &[1, 2]);
            (
                format!(
                    "struct E {{
  int* p; int d;
  E():p(nullptr),d(1) {{}}
  ~E() {{ if(p) *p=5*(*p)+d; }}
}};
struct Owner {{
  E xs[2];
  Owner(int& n) {{
    xs[0].p=&n; xs[1].p=&n; ++xs[1].d;
    n=5*n+xs[0].d; n=5*n+xs[1].d;
  }}
}};
int main() {{ int n={a}; {{ Owner o(n); }} return n%251; }}"
                ),
                (append(before, &[2, 1]) % 251) as u8,
            )
        }
        7..=11 => unwind(kind, a, k, flag),
        _ => unreachable!(),
    }
}

pub fn invalid() -> Vec<(String, &'static str)> {
    let expired = "object outside its lifetime";
    vec![
        ("struct O{int a[2];}; int main(){O o{{1,2}};return o.a[2];}".into(),"out-of-bounds access"),
        ("struct O{int a[2];}; int main(){int* p=nullptr;{O o{{1,2}};p=o.a;}return p[1];}".into(),expired),
        ("struct E{int v;E():v(3){} ~E(){}}; struct O{E a[2];}; int main(){O* p=new O;E& r=p->a[1];delete p;return r.v;}".into(),expired),
        ("struct E{int v;E(int*& p,bool fail):v(4){if(fail)throw 1;p=&v;} ~E(){}}; struct O{E a[2];O(int*& p):a{{p,false},{p,true}}{}}; int main(){int* p=nullptr;try{O o(p);}catch(...){return *p;}return 0;}".into(),expired),
    ]
}

// C arrays stored inside complete objects. "Enter" denotes constructor
// body entry, which follows initialization of that object's subobjects.
use super::trace_check::{Event, Kind, checker};
use Kind::{Complete as C, Destroy as D, Enter as E, Fail as F};

pub const SHAPES: u8 = 12;

fn monitor(generation: u8, word: &[(Kind, u8)]) -> String {
    let expected: Vec<_> = word
        .iter()
        .map(|&(kind, slot)| Event {
            kind,
            slot,
            generation,
        })
        .collect();
    checker(&expected)
}

// [class.base.init], [class.dtor]. Declaration order determines when the
// array and siblings are built even with reversed mem-initializers.
// The owner destructor body runs before any of their destructors.
fn ordered(generation: u8, k: u8, heap: bool) -> (String, u8) {
    let owner = 5 + k;
    let trace = monitor(
        generation,
        &[
            (E, 1),
            (C, 1),
            (E, 2),
            (C, 2),
            (E, 3),
            (C, 3),
            (E, 4),
            (C, 4),
            (E, owner),
            (C, owner),
            (D, owner),
            (D, 4),
            (D, 3),
            (D, 2),
            (D, 1),
        ],
    );
    let body = if heap {
        "Owner* p=new Owner(t); delete p;"
    } else {
        "{ Owner o(t); }"
    };
    (
        format!(
            "{trace}
struct E {{
  Trace* p; int id;
  E(Trace& t,int d):p(&t),id(d) {{ t.push(0,id,{generation}); t.push(1,id,{generation}); }}
  ~E() {{ p->push(3,id,{generation}); }}
}};
struct Owner {{
  E before; E items[2]; E after;
  Owner(Trace& t):after(t,4),items{{{{t,2}},{{t,3}}}},before(t,1) {{
    t.push(0,{owner},{generation}); t.push(1,{owner},{generation});
  }}
  ~Owner() {{ before.p->push(3,{owner},{generation}); }}
}};
int main() {{ Trace t{{}}; {body} return t.accepted(); }}"
        ),
        1,
    )
}

fn nested(generation: u8, k: u8) -> (String, u8) {
    let base = 2 + k;
    let (a, b) = (base + 1, base + 2);
    let trace = monitor(
        generation,
        &[
            (E, 1),
            (C, 1),
            (E, a),
            (C, a),
            (E, 2),
            (C, 2),
            (E, b),
            (C, b),
            (D, b),
            (D, 2),
            (D, a),
            (D, 1),
        ],
    );
    (
        format!(
            "{trace}
struct Leaf {{
  Trace* p; int id;
  Leaf(Trace& t,int d):p(&t),id(d) {{ t.push(0,id,{generation}); t.push(1,id,{generation}); }}
  ~Leaf() {{ p->push(3,id,{generation}); }}
}};
struct Item {{
  Leaf leaf;
  Item(Trace& t,int d):leaf(t,d) {{
    t.push(0,d+{base},{generation}); t.push(1,d+{base},{generation});
  }}
  ~Item() {{ leaf.p->push(3,leaf.id+{base},{generation}); }}
}};
struct Owner {{ Item xs[2]; }};
int main() {{ Trace t{{}}; {{ Owner o{{{{{{t,1}},{{t,2}}}}}}; }} return t.accepted(); }}"
        ),
        1,
    )
}

// With no constructor argument the default elements cannot log at entry.
// Observe their initialized state when the owner's body gets control.
fn default_elements(generation: u8) -> (String, u8) {
    let trace = monitor(generation, &[(D, 2), (D, 1)]);
    (
        format!(
            "{trace}
struct E {{
  Trace* p; int id;
  E():p(nullptr),id(1) {{}}
  ~E() noexcept(false) {{ if(!p) throw 254; p->push(3,id,{generation}); }}
}};
struct Owner {{
  E xs[2];
  Owner(Trace& t) {{
    if(xs[0].p || xs[1].p || xs[0].id!=1 || xs[1].id!=1) throw 253;
    xs[0].p=&t; xs[1].p=&t; ++xs[1].id;
  }}
}};
int main() {{ Trace t{{}}; {{ Owner o(t); }} return t.accepted(); }}"
        ),
        1,
    )
}

// [except.ctor] The failed element's completed children precede earlier
// array elements in rollback. For 7/8 the default constructor has no log.
// Check its exception separately. The handler cannot observe which
// default element threw or emit an event at the point of failure.
fn unwind(kind: u8, generation: u8, code: u8, heap: bool) -> (String, u8) {
    let word: &[(Kind, u8)] = match kind {
        7 => &[(E, 1), (C, 1), (D, 1)],
        8 => &[
            (E, 1),
            (C, 1),
            (E, 2),
            (C, 2),
            (E, 3),
            (C, 3),
            (D, 3),
            (D, 2),
            (D, 1),
        ],
        9 => &[
            (E, 1),
            (C, 1),
            (E, 2),
            (C, 2),
            (E, 3),
            (F, 3),
            (D, 2),
            (D, 1),
        ],
        10 => &[
            (E, 1),
            (C, 1),
            (E, 2),
            (C, 2),
            (E, 3),
            (C, 3),
            (E, 5),
            (F, 5),
            (D, 3),
            (D, 2),
            (D, 1),
        ],
        11 => &[
            (E, 1),
            (C, 1),
            (E, 2),
            (C, 2),
            (E, 6),
            (C, 6),
            (E, 3),
            (C, 3),
            (E, 7),
            (F, 7),
            (D, 3),
            (D, 6),
            (D, 2),
            (D, 1),
        ],
        _ => unreachable!(),
    };
    let trace = monitor(generation, word);
    let default_code = 32 + code;
    let (ty, init, after) = match kind {
        7 => ("E items[2];", "", "false"),
        8 => ("E items[3];", "items{{t,2,false},{t,3,false}},", "false"),
        9 => ("E items[2];", "items{{t,2,false},{t,3,true}},", "false"),
        10 => ("E items[2];", "items{{t,2,false},{t,3,false}},", "true"),
        11 => ("Item items[2];", "items{{t,2,false},{t,3,true}},", "false"),
        _ => unreachable!(),
    };
    let nested = if kind == 11 {
        format!(
            "struct Item {{
  E leaf;
  Item(Trace& t,int d,bool fail):leaf(t,d,false) {{
    t.push(0,d+4,{generation});
    if(fail) {{ t.push(2,d+4,{generation}); throw 5; }}
    t.push(1,d+4,{generation});
  }}
  ~Item() {{ leaf.p->push(3,leaf.id+4,{generation}); }}
}};"
        )
    } else {
        String::new()
    };
    let attempt = if heap {
        "Owner* p=new Owner(t); delete p;"
    } else {
        "Owner o(t);"
    };
    let payload = match kind {
        7 | 8 => default_code,
        11 => 5,
        _ => code,
    };
    let source = format!(
        "{trace}
struct E {{
  Trace* p; int id;
  E():p(nullptr),id(0) {{ throw {default_code}; }}
  E(Trace& t,int d,bool fail):p(&t),id(d) {{
    t.push(0,id,{generation});
    if(fail) {{ t.push(2,id,{generation}); throw {code}; }}
    t.push(1,id,{generation});
  }}
  ~E() noexcept(false) {{ if(!p) throw 254; p->push(3,id,{generation}); }}
}};
{nested}
struct Owner {{
  E before; {ty} E after;
  Owner(Trace& t):before(t,1,false),{init}after(t,5,{after}) {{}}
  ~Owner() {{ before.p->push(3,8,{generation}); }}
}};
int main() {{
  Trace t{{}};
  try {{ {attempt} }} catch(int x) {{
    if(x!={payload}) return 0;
    return t.accepted();
  }}
  return 255;
}}"
    );
    (source, 1)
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
        5 => nested(a, k),
        6 => default_elements(a),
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

// The lengths exceed the old translation limit. Each emitted loop is bounded by
// n, and a failing copy can schedule at most n completed element destructors.
pub const COPY_SHAPES: u8 = 6;

pub fn copy_array(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    let n = 33 + k;
    let last = n - 1;
    let init = if flag { "static_cast<O&&>(x)" } else { "x" };
    match kind {
        0 => (
            format!(
                "struct O {{ int v[{n}]; int* p[{n}]; }};
int main() {{
  O x{{{{{a}}}, {{}}}}; x.v[{last}]={k}; x.p[1]=&x.v[{last}];
  O y={init}; ++*y.p[1]; ++y.v[0];
  if (y.p[0] || y.p[1]!=&x.v[{last}] || y.v[5]) return 255;
  return x.v[0]+y.v[0]+x.v[{last}]+y.v[{last}];
}}"
            ),
            2 * (a + k) + 2,
        ),
        1 | 2 => {
            // When no move is declared, the xvalue still selects the const copy.
            let mov = if kind == 1 {
                "E(E&& e):n(e.n+2),self(this){e.n=0;}"
            } else {
                ""
            };
            let moved = flag && kind == 1;
            let expected = if moved { a + 2 } else { 2 * a + 1 };
            (
                format!(
                    "struct E {{
  int n; E* self;
  E():n({a}),self(this){{}}
  E(const E& e):n(e.n+1),self(this){{}} {mov}
}};
struct O{{E es[{n}];}};
int main() {{
  O x; O y={init};
  for(int j=0;j<{n};++j) if(y.es[j].self!=y.es+j) return 255;
  return x.es[{last}].n+y.es[{last}].n;
}}"
                ),
                expected,
            )
        }
        3 => {
            // Changing the last source through the first element is sequenced
            // before the last copy constructor reads it.
            (
                format!(
                    "struct E {{
  int n; int* later;
  E():n({a}),later(nullptr){{}}
  E(const E& e):n(e.n),later(nullptr){{ if(e.later)*e.later+={k}+1; }}
}};
struct O{{E es[{n}];}};
int main() {{
  O x; x.es[0].later=&x.es[{last}].n;
  O y={init}; return y.es[0].n+y.es[{last}].n;
}}"
                ),
                2 * a + k + 1,
            )
        }
        4 | 5 => {
            let stop = if kind == 4 { last } else { a % n };
            (
                format!(
                    "struct E {{
  int id; int* count; bool copy;
  E():id(0),count(nullptr),copy(false){{}}
  E(const E& e):id(e.id),count(e.count),copy(true){{if(id=={stop})throw {a};}}
  ~E(){{if(copy){{ if(id!={stop}-1-*count)*count=-100; else ++*count; }}}}
}};
struct O{{E es[{n}];}};
int main() {{
  int destroyed=0; O x;
  for(int j=0;j<{n};++j){{x.es[j].count=&destroyed; x.es[j].id=j;}}
  try {{ O y={init}; }} catch(int code) {{
    if(destroyed!={stop})return 255;
    return code+destroyed;
  }}
  return 254;
}}"
                ),
                a + stop,
            )
        }
        _ => unreachable!(),
    }
}

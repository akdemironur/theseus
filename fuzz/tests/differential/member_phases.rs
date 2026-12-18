// N4861 [class.base.init]/13,16 and [dcl.init.aggr]/2,6. The declaration
// order fixes which subobjects are ready when the next initializer runs.
// All reads through a saved pointer follow initialization of its target.
pub const SHAPES: u8 = 15;

pub fn member_phase(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    // Use a positive delta to make the two observations distinguishable.
    let d = k + 1;
    let case = |types: &str, body: &str, expected: u8| {
        (
            format!("{types}\nint main() {{ int a={a}; int d={d}; {body} }}"),
            expected,
        )
    };
    match kind {
        0 => {
            // D27. Even an indirect call on this is now after the base.
            let call = if flag { "call(this)" } else { "read()" };
            case(
                &format!(
                    "struct B {{int n; B(int x):n(x){{}}}};
struct O; int call(O*);
struct O:B {{
  int v;
  int read() {{return n;}}
  O(int a,int d):B(a),v({call}+d){{}}
}};
int call(O* p){{return p->read();}}"
                ),
                "O o(a,d); return o.v;",
                a + d,
            )
        }
        1 => {
            // Inherited and own methods both see the completed base objects.
            let read = if flag { "get()+y" } else { "sum()" };
            case(
                &format!(
                    "struct B {{int x; B(int a):x(a){{}} int get(){{return x;}}}};
struct C {{int y; C(int d):y(d){{}}}};
struct O:B,C {{
  int seen;
  int sum(){{return x+y;}}
  O(int a,int d):B(a),C(d),seen({read}){{}}
}};"
                ),
                "O o(a,d); return o.seen;",
                a + d,
            )
        }
        2 => {
            // D29. The omitted scalar has completed vacuous initialization
            // when the next initializer stores through the retained pointer.
            let write = if flag { "*p=a" } else { "gap=a" };
            case(
                &format!(
                    "struct O {{
  int* p; int gap; int seen;
  O(int a):p(&gap),seen({write}){{}}
}};"
                ),
                "O o(a); *o.p+=d; return o.seen+o.gap;",
                2 * a + d,
            )
        }
        3 => {
            let (ty, cell) = if flag {
                ("v[2][3]", "v[1][2]")
            } else {
                ("v[3]", "v[2]")
            };
            case(
                &format!(
                    "struct O {{
  int* p; int {ty}; int seen;
  O(int a):p(&{cell}),seen(*p=a){{}}
}};"
                ),
                &format!("O o(a); o.{cell}+=d; return o.seen+*o.p;"),
                2 * a + d,
            )
        }
        4 => {
            // The nested aggregate is already the parent's member while
            // its second field reads its completed first field.
            let read = if flag { "o.pair.x" } else { "o.self->pair.x" };
            case(
                "struct Pair {int x,y;}; struct O {O* self; Pair pair;};",
                &format!(
                    "O o{{&o,{{a,{read}+d}}}};
  if(o.self!=&o) return 255;
  return o.pair.x+o.pair.y;"
                ),
                2 * a + d,
            )
        }
        5 => {
            let read = if flag { "o.v[1].x" } else { "o.v[0].y" };
            case(
                "struct Pair {int x,y;}; struct O {Pair v[2];};",
                &format!(
                    "O o{{{{{{a,o.v[0].x+d}},{{o.v[0].y,{read}+1}}}}}};
  return o.v[0].x+o.v[1].y;"
                ),
                2 * a + d + 1,
            )
        }
        6 => {
            // [basic.life]/6-7. Keep the address of the class itself.
            // Selecting its member n waits until the nested object is live.
            let ptr = if flag { "&o.future" } else { "save(o.future)" };
            case(
                "struct E {int n;}; E* save(E& e){return &e;}
struct O {E* saved; E future;};",
                &format!(
                    "O o{{{ptr},{{a}}}};
  if(o.saved!=&o.future) return 255;
  o.saved->n+=d; return o.future.n;"
                ),
                a + d,
            )
        }
        7 => {
            let ptr = if flag { "&future" } else { "&this->future" };
            case(
                &format!(
                    "struct E {{int n; E(int v):n(v){{}}}};
struct O {{
  E* p; E future; int seen;
  O(int a,int d):p({ptr}),future(a),seen(p->n+d){{}}
}};"
                ),
                "O o(a,d); if(o.p!=&o.future) return 255; return o.seen;",
                a + d,
            )
        }
        8 => {
            let reference = if flag { "o.future" } else { "keep(o.future)" };
            case(
                "struct E {int n;}; E& keep(E& e){return e;}
struct O {E& alias; E future;};",
                &format!(
                    "O o{{{reference},{{a}}}};
  if(&o.alias!=&o.future) return 255;
  o.alias.n+=d; return o.future.n;"
                ),
                a + d,
            )
        }
        9 => {
            let i = u8::from(flag);
            case(
                "struct E {int n;}; struct O {E* p[2]; E v[2];};",
                &format!(
                    "O o{{{{&o.v[1],&o.v[0]}},{{{{a}},{{d}}}}}};
  if(o.p[0]!=o.v+1 || o.p[1]!=o.v) return 255;
  ++o.p[{i}]->n; return o.v[0].n+o.v[1].n;"
                ),
                a + d + 1,
            )
        }
        10 => {
            let first = if flag { "x.self->n" } else { "x.n" };
            case(
                &format!(
                    "struct E {{
  E* self; int n;
  E(E* dst,int x):self(dst),n(x){{if(dst!=this) n=100;}}
}};
struct O {{
  E x,y;
  O(int a,int d):x(&x,a),y(&y,{first}+d){{}}
}};"
                ),
                "O o(a,d); if(o.x.self!=&o.x || o.y.self!=&o.y) return 255; return o.x.n+o.y.n;",
                2 * a + d,
            )
        }
        11 => {
            // D28 control. The constructor's member initializers have
            // separate full-expressions. The temporary is destroyed between
            // the two scalar initializers.
            let init = if flag {
                "T{out,delta}.n"
            } else {
                "read(T{out,delta})"
            };
            case(
                &format!(
                    "struct T {{int& n; int d; ~T(){{n+=d;}}}};
int read(const T& t){{return t.n;}}
struct E {{
  int& out; int delta;
  int before={init}; int after=out;
  E(int& n,int d):out(n),delta(d){{}}
}};"
                ),
                "E e(a,d); return e.before+e.after;",
                2 * a + d,
            )
        }
        12 => {
            let read = if flag { "o.s.v[1][0]" } else { "o.s.v[0][1]" };
            case(
                "struct S {int v[2][2];}; struct O {S s; int total;};",
                &format!(
                    "O o{{{{{{{{a,o.s.v[0][0]+d}},{{o.s.v[0][1],{read}+1}}}}}},o.s.v[1][1]}};
  return o.s.v[0][0]+o.total;"
                ),
                2 * a + d + 1,
            )
        }
        13 => {
            // A throw after the completed member destroys it exactly once,
            // and skips the owner's body [except.ctor].
            let arg = if flag { "*p" } else { "e" };
            case(
                &format!(
                    "struct E {{
  int& out; int n;
  E(int& log,int a):out(log),n(a){{}}
  ~E(){{out+=n;}}
}};
int stop(const E& e,int d){{throw e.n+d;}}
struct O {{
  E* p; E e; int last;
  O(int& n,int a,int d):p(&e),e(n,a),last(stop({arg},d)){{}}
  ~O(){{e.out=100;}}
}};"
                ),
                "int n=0; try{O o(n,a,d);} catch(int i){return n+i;} return 255;",
                2 * a + d,
            )
        }
        14 => {
            // D31. The inner temporary finishes first. At the end of the
            // full-expression the outer destructor writes the tens digit
            // and the inner one writes the units [class.temporary]/4,7.
            let inner = a % 4 + 1;
            let outer = inner + k % 5 + 1;
            let read = if flag { "read(E{log,n})" } else { "E{log,n}.n" };
            case(
                "struct E {int& log; int n; ~E(){log=10*log+n;}};
int read(const E& e){return e.n;}",
                &format!(
                    "int log=0; int n=a%4+1;
  E{{log,{read}+(d-1)%5+1}}; return log;"
                ),
                10 * outer + inner,
            )
        }
        _ => unreachable!(),
    }
}

// Lean only. D27 prohibits calls before all bases have been initialized.
// D29 prohibits access before a member's own initialization, even when
// the initializer was omitted and would otherwise perform no stores.
pub fn invalid() -> Vec<(String, &'static str)> {
    let base = "member call before base initialization";
    let early = "outside its lifetime";
    let class = |fields: &str, init: &str| {
        format!("struct O{{{fields} O():{init}{{}}}}; int main(){{O o;}}")
    };
    vec![
        (
            "struct B{B(int){}};
struct O:B{int f(){return 1;} O():B(f()){}};
int main(){O o;}"
                .into(),
            base,
        ),
        (
            "struct B{B(int){}}; struct O; int call(O*);
struct O:B{int f(){return 1;} O():B(call(this)){}};
int call(O* p){return p->f();}
int main(){O o;}"
                .into(),
            base,
        ),
        (
            "struct B{int f(){return 0;}}; struct C{C(int){}};
struct O:B,C{O():C(f()){}};
int main(){O o;}"
                .into(),
            base,
        ),
        (class("int x,y;", "x(y=1),y(2)"), early),
        (class("int x,v[2];", "x(v[1]=1),v{2,3}"), early),
        (class("int* p;int gap,x,y;", "p(&y),x(*p=1)"), early),
        (class("int* p;int gap,x,v[2];", "p(&v[1]),x(*p=1)"), early),
        (class("int gap,x;", "x(gap)"), "indeterminate"),
        (
            "struct E{int n;}; struct O{int x;E future;};
int main(){O o{o.future.n,{1}};}"
                .into(),
            early,
        ),
        (
            "struct E{int n;E(int x):n(x){}};
struct O{E* p;int x;E future;O():p(&future),x(p->n),future(1){}};
int main(){O o;}"
                .into(),
            early,
        ),
    ]
}

// The aggregate's default member initializers share one full-expression
// [intro.execution]/3.5,5. In both forms y receives the old value. Only
// after both aggregate elements finish do the temporaries update n.
pub const REDUCED: &str = "struct T{int& n;~T(){n=42;}};
struct E{int& n;int x=T{n}.n;int y=n;};
int main(){int n=0;E e{n};return n-e.y;}";

pub fn strict_array(a: u8, k: u8, flag: bool) -> (String, u8) {
    let init = if flag { "T{n}.n" } else { "read(T{n})" };
    let delta = k + 1;
    let value = a + delta;
    (
        format!(
            "struct T{{int& n;~T(){{n={value};}}}};
int read(const T& t){{return t.n;}}
struct E{{int& n;int x={init};int y=n;}};
int main(){{int n={a};E e[2]{{{{n}},{{n}}}};return n-e[1].y;}}"
        ),
        delta,
    )
}

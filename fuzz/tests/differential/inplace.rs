// N4861 [basic.scope.pdecl]/1 and [basic.life]/1,6,7. The initializer can
// name its destination's storage. Before initialization completes the helper
// only saves the address, never accessing the value of the destination.
pub const SHAPES: u8 = 16;

pub fn inplace(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    let extra = u8::from(flag);
    match kind {
        0 => {
            let (param, arg, ptr) = if flag {
                ("int& n", "x", "&n")
            } else {
                ("int* n", "&x", "n")
            };
            (
                format!(
                    "int keep({param},int*& out) {{out={ptr};return {a};}}
int main() {{
  int* p=nullptr; int x=keep({arg},p);
  if(p!=&x) return 255;
  *p+={k}; return x;
}}"
                ),
                a + k,
            )
        }
        1 => {
            let init = if flag { "&x" } else { "&*&x" };
            (
                format!(
                    "int main(){{
  int x={k}; int result=0;
  {{ int* p=nullptr; int x=(p={init},{a}); ++*p; result=x; }}
  return result+x;
}}"
                ),
                a + k + 1,
            )
        }
        2 => {
            let arg = if flag { "*&x" } else { "x" };
            (
                format!(
                    "int& forward(int& v) {{return v;}}
int save(int* p,int*& out) {{out=p;return {a};}}
int main() {{
  int* p=nullptr; int x=save(&forward({arg}),p);
  x+={k}; return *p;
}}"
                ),
                a + k,
            )
        }
        3 => {
            // Each recursive invocation of the declaration has fresh storage.
            let depth = k;
            (
                format!(
                    "int descend(int& dst,int*& out,int depth){{
  out=&dst;
  if(depth==0) return {a};
  int* q=nullptr; int x=descend(x,q,depth-1);
  if(q!=&x || q==out) return 240;
  return *q+1;
}}
int main(){{
  int* p=nullptr; int x=descend(x,p,{depth});
  *p+={extra}; return x;
}}"
                ),
                a + depth + extra,
            )
        }
        4 => {
            let init = if flag { "&p" } else { "&*&p" };
            (
                format!(
                    "int* keep(int** dst,int**& out,int* val) {{out=dst; return val;}}
int main() {{
  int x={a}; int** slot=nullptr;
  int* p=keep({init},slot,&x);
  if(slot!=&p || *slot!=&x) return 255;
  **slot+={k}; return *p;
}}"
                ),
                a + k,
            )
        }
        5 => (
            format!(
                "bool init(bool& b,bool*& saved) {{saved=&b; return {flag};}}
int main() {{
  bool* ptr=nullptr; bool x=init(x,ptr);
  *ptr=!*ptr; return x?{a}:{k};
}}"
            ),
            if flag { k } else { a },
        ),
        6 => {
            // Both temporaries save the address of the new object.
            // [intro.execution]/5 and [class.temporary]/4 place cleanup after
            // initialization. The strict campaign also tests the scalar
            // destructor's direct write through that address (D26).
            let program = if flag {
                format!(
                    "struct R {{int n;}};
struct Last {{R* p; ~Last(){{p->n+={k};}}}};
int main() {{R obj{{(Last{{&obj}},{a})}}; return obj.n;}}"
                )
            } else {
                format!(
                    "struct Last {{int* p; int*& out; ~Last(){{out=p;}}}};
int start(const Last& tag){{return {a};}}
int main() {{
  int* saved=nullptr; int x=start(Last{{&x,saved}});
  if(saved!=&x) return 255;
  *saved+={k}; return x;
}}"
                )
            };
            (program, a + k)
        }
        7 => {
            // The unselected operand never evaluates its self-read.
            let init = if flag {
                format!("true ? {a} : x")
            } else {
                format!("false ? x : {a}")
            };
            (format!("int main() {{int x={init}; return x+{k};}}"), a + k)
        }
        8 => {
            // [class.cdtor]/1-3. Before entering the constructor, form only
            // &obj. In the constructor use this to access earlier members.
            let init = if flag {
                format!("obj(&obj,{a})")
            } else {
                format!("obj{{&obj,{a}}}")
            };
            (
                format!(
                    "struct R {{
  R* saved; int n; int later;
  R(R* p,int i):saved(p),n(i),later(this->n+{k}){{if(p!=this) later=190;}}
}};
int main() {{R {init}; ++obj.saved->n; return obj.n+obj.later;}}"
                ),
                2 * a + k + 1,
            )
        }
        9 => {
            let arg = if flag { "*&obj" } else { "obj" };
            (
                format!(
                    "struct R {{
  R& self; int n;
  R(R& x,int v):self(x),n(v){{}}
}};
int main() {{
  R obj({arg},{a});
  if(&obj.self!=&obj) return 255;
  obj.self.n+={k}; return obj.n;
}}"
                ),
                a + k,
            )
        }
        10 => {
            let arg = if flag { "&obj" } else { "same(obj)" };
            (
                format!(
                    "struct R {{R* self; int n;}};
R* same(R& ref) {{return &ref;}}
int main() {{
  R obj{{{arg},{a}}};
  if(obj.self!=&obj) return 255;
  obj.self->n+={k}; return obj.n;
}}"
                ),
                a + k,
            )
        }
        11 => {
            // [dcl.init.aggr]/2,6. The first aggregate member is complete
            // when the second takes its address. Read only after both finish.
            let arg = if flag { "&obj.x" } else { "address(obj.x)" };
            (
                format!(
                    "struct R {{int x; int* saved;}};
int* address(int& x){{return &x;}}
int main() {{
  R obj{{{a},{arg}}};
  *obj.saved+={k}; return obj.x;
}}"
                ),
                a + k,
            )
        }
        12 => {
            // [dcl.init.aggr]/5,6. A default member initializer uses the
            // aggregate's implicit receiver to read the earlier member.
            let step = k + extra;
            (
                format!(
                    "struct R {{R* self; int n; int later=n+{step};}};
int main() {{
  R obj{{&obj,{a}}};
  ++obj.self->n; return obj.n+obj.later;
}}"
                ),
                2 * a + step + 1,
            )
        }
        13 => {
            let init = if flag {
                format!("R obj{{{a},&obj}};")
            } else {
                format!("R obj=R{{{a},&obj}};")
            };
            (
                format!(
                    "struct R {{
  int n; R* self;
  int v[2]{{n,n+{k}}}; int total=v[0]+v[1];
}};
int main() {{{init} return obj.self->total;}}"
                ),
                2 * a + k,
            )
        }
        14 => {
            // [except.ctor]. Only the completed child runs its destructor.
            let step = k + extra;
            (
                format!(
                    "struct Guard {{int& out; Guard(int& x):out(x){{}} ~Guard(){{++out;}}}};
struct R {{
  Guard guard;
  R(R* dst,int& out):guard(out){{if(this==dst) throw {step};}}
  ~R(){{guard.out=200;}}
}};
int main() {{
  int n={a};
  try {{ R obj(&obj,n); }} catch(int e) {{return n+e;}}
  return 255;
}}"
                ),
                a + step + 1,
            )
        }
        15 => {
            let init = if flag {
                format!("R obj=R(&obj,n,{a});")
            } else {
                format!("R obj(&obj,n,{a});")
            };
            (
                format!(
                    "struct R {{
  R* saved; int& out; int n;
  R(R* dst,int& log,int x):saved(dst),out(log),n(x){{}}
  ~R(){{out=saved==this?n:255;}}
}};
int main() {{
  int n=0;
  {{ {init} obj.saved->n+={k}; }}
  return n;
}}"
                ),
                a + k,
            )
        }
        _ => unreachable!(),
    }
}

// D26. Even the reduced reproducer overwrites the initializer's value.
// A constant store removes any dependence on the old contents of x.
pub const REDUCED: &str = "struct Last {int* p; ~Last(){*p=42;}};
int main(){int x=(Last{&x},1);return x;}";

pub fn cleanup(a: u8, k: u8, flag: bool) -> (String, u8) {
    let step = k + u8::from(flag);
    (
        format!(
            "struct Last {{int* p; ~Last(){{*p+={step};}}}};
int start(const Last& tag) {{return {a};}}
int main() {{int x=start(Last{{&x}}); return x;}}"
        ),
        a + step,
    )
}

// These sources are only executed in Lean. [basic.life]/7 forbids accessing
// the scalar before its initialization completes. [class.cdtor]/1 also
// restricts even naming a nontrivial class's member before the constructor.
pub fn invalid() -> Vec<(String, &'static str)> {
    let life = "outside its lifetime";
    [
        "int main(){int x=x;return x;}",
        "int main(){int x=(x=1,2);return x;}",
        "int read(int& n){return n;} int main(){int x=read(x);return x;}",
        "int set(int* p){*p=1;return 2;} int main(){int x=set(&x);return x;}",
        "struct R{int n; R(int* p):n(1){}}; int main(){R obj(&obj.n);return obj.n;}",
        "struct R{R(int){} int get(){return 1;}}; int main(){R obj(obj.get());return 1;}",
        "struct R{int n;}; int main(){R obj{obj.n};return obj.n;}",
        "int main(){int* p=nullptr; {int x=(p=&x,1);} return *p;}",
    ]
    .map(|source| (source.into(), life))
    .into()
}

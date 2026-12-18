// N4861 [class.cdtor]/3. Converting X to B requires X and every intervening
// class derived from B to have started construction and not finished
// destruction. The address of B itself can be saved before B starts.
pub const SHAPES: u8 = 12;

pub fn base_phase(kind: u8, a: u8, k: u8, by_ref: bool) -> (String, u8) {
    let d = k + 1;
    let (mode, arg, addr) = if by_ref {
        ("&", "*this", "&p")
    } else {
        ("*", "this", "p")
    };
    let branch = if by_ref {
        "static_cast<Left&>(*this)"
    } else {
        "static_cast<Left*>(this)"
    };
    let get = if by_ref {
        "&convert(*owner)"
    } else {
        "convert(owner)"
    };
    let same_target = format!(
        "int main() {{
  D obj({a}); B* b=&obj;
  if (obj.saved!=b) return 255;
  obj.saved->n+={d}; return obj.n;
}}"
    );
    match kind {
        0..=2 => {
            // Pass the address as an argument to the base's own constructor.
            // The two-base case also makes the conversion adjust the pointer.
            let bases = ["B", "Side,B", "virtual B"][usize::from(kind)];
            (
                format!(
                    "struct Side {{int x=0;}};
struct B {{
  B* saved; int n;
  B(B{mode} p,int x):saved({addr}),n(saved==this ? x : 100){{}}
}};
struct D : {bases} {{D(int x):B({arg},x){{}}}};
{same_target}"
                ),
                a + d,
            )
        }
        3 => (
            // The first base stores the address of its later sibling.
            // No access to B's members occurs until both have finished.
            format!(
                "struct B;
struct First {{B* saved; First(B{mode} p):saved({addr}){{}}}};
struct B {{int n; B(int x):n(x){{}}}};
struct D : First,B {{D(int x):First(static_cast<B{mode}>({arg})),B(x){{}}}};
{same_target}"
            ),
            a + d,
        ),
        4 | 8 => {
            // In the indirect case Mid has started when the helper converts
            // D to B, even though B's initializer is still being evaluated.
            let (parent, initializers) = if kind == 4 {
                (
                    "B",
                    format!(
                        "struct B {{
  B* saved; int n;
  B(D* owner,int x):saved({get}),n(saved==this ? x : 100){{}}
}};"
                    ),
                )
            } else {
                (
                    "Mid",
                    format!(
                        "struct B {{
  B* saved; int n;
  B(B* p,int x):saved(p),n(saved==this ? x : 100){{}}
}};
struct Mid:B {{Mid(D* owner,int x):B({get},x){{}}}};"
                    ),
                )
            };
            (
                format!(
                    "struct D; struct B; B{mode} convert(D{mode} q);
{initializers}
struct D : {parent} {{D(int x):{parent}(this,x){{}}}};
B{mode} convert(D{mode} q){{return q;}}
{same_target}"
                ),
                a + d,
            )
        }
        5..=7 => {
            // A conversion through Left is ready before Right starts. A
            // conversion from D needs *both* branches, even if the frontend
            // records a single virtual edge. Test it during and after Right.
            let types = match kind {
                5 => format!(
                    "struct Right : virtual V {{V* saved; Right(V{mode} p):saved({addr}){{}}}};
struct D : Left,Right {{D():Right({branch}){{}}}};"
                ),
                6 => {
                    format!(
                        "struct D; V{mode} convert(D{mode} p);
struct Right : virtual V {{V* saved; Right(D* owner):saved({get}){{}}}};
struct D : Left,Right {{D():Right(this){{}}}};
V{mode} convert(D{mode} p){{return p;}}"
                    )
                }
                _ => format!(
                    "struct Right : virtual V {{}};
struct Last {{V* saved; Last(V{mode} p):saved({addr}){{}}}};
struct D : Left,Right,Last {{D():Last(static_cast<V{mode}>({arg})){{}}}};"
                ),
            };
            (
                format!(
                    "struct V {{int n={a};}};
struct Left : virtual V {{}};
{types}
int main() {{
  D obj; V* v=&obj;
  if (obj.saved!=v) return 255;
  obj.saved->n+={d}; return obj.n;
}}"
                ),
                a + d,
            )
        }
        9 => (
            // The derived constructor fails. Only its completed base owns
            // a destructor in the unwind [except.ctor].
            format!(
                "struct B {{
  int& out;
  B(B{mode} p,int& log):out(log){{out={addr}==this ? {a} : 100;}}
  ~B(){{out+={d};}}
}};
struct D:B {{
  D(int& log):B({arg},log){{throw 0;}}
  ~D(){{out+=100;}}
}};
int main() {{int log=0; try{{D obj(log);}} catch(int){{return log;}} return 255;}}"
            ),
            a + d,
        ),
        10 => {
            // Right's destructor has not yet finished, and Left is live.
            (
                format!(
                    "struct D; struct V {{}}; V{mode} convert(D{mode} p);
struct Left : virtual V {{}};
struct Right : virtual V {{
  D* owner; int& out;
  Right(D* p,int& log):owner(p),out(log){{}}
  ~Right(){{out={get}==this ? {a}+{d} : 100;}}
}};
struct D : Left,Right {{D(int& log):Right(this,log){{}}}};
V{mode} convert(D{mode} p){{return p;}}
int main() {{int log=0; {{D obj(log);}} return log;}}"
                ),
                a + d,
            )
        }
        11 => {
            // Two unrelated nonvirtual V objects. The explicit first step
            // selects Left's V, whose identity survives Right's construction.
            (
                format!(
                    "struct V {{int n; V(int x):n(x){{}}}};
struct Left:V {{Left():V({a}){{}}}};
struct Right:V {{V* saved; Right(V{mode} p):V({d}),saved({addr}){{}}}};
struct D:Left,Right {{D():Right({branch}){{}}}};
int main() {{
  D obj; Left* l=&obj; Right* r=&obj;
  if (l!=obj.saved || r==obj.saved) return 255;
  obj.saved->n+={d}; return l->n+r->n;
}}"
                ),
                a + 2 * d,
            )
        }
        _ => unreachable!(),
    }
}

// Lean only. Make the conversion itself the first forbidden operation.
// No case dereferences the result or calls a method on the final object.
pub fn invalid() -> Vec<(String, &'static str)> {
    let mut cases = Vec::new();
    for (mode, arg) in [("*", "this"), ("&", "*this")] {
        cases.push(format!(
            "struct V {{}}; struct Mid:V {{Mid(V{mode},int){{}}}};
struct D:Mid {{D():Mid({arg},0){{}}}}; int main(){{D d;}}"
        ));
        cases.push(format!(
            "struct V {{}}; struct L:virtual V {{}};
struct R:virtual V {{R(V{mode},int){{}}}};
struct D:L,R {{D():R({arg},0){{}}}}; int main(){{D d;}}"
        ));
    }
    cases.extend([
        // A helper cannot make the not-yet-started R branch ready.
        "struct V {}; struct D; V* convert(D*);
struct L:virtual V {}; struct R:virtual V {R(V*){}};
struct D:L,R {D():R(convert(this)){}};
V* convert(D* p){return p;} int main(){D d;}"
            .into(),
        // Even a direct virtual edge to V must account for R.
        "struct V {}; struct R:virtual V {R(V*){}};
struct D:virtual V,R {D():R(this){}}; int main(){D d;}"
            .into(),
        // The owner's constructor has not started yet.
        "struct B {}; struct D:B {D(B*){}}; int main(){D d(&d);}".into(),
        // In L's destructor the sibling R has already finished destruction.
        "struct D; struct V {}; V* convert(D*);
struct L:virtual V {D* owner; L(D* p):owner(p){} ~L(){convert(owner);}};
struct R:virtual V {~R(){}};
struct D:L,R {D():L(this){}};
V* convert(D* p){return p;} int main(){D d;}"
            .into(),
    ]);
    cases
        .into_iter()
        .map(|s| (s, "outside its lifetime"))
        .collect()
}

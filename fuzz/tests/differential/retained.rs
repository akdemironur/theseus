// N4861 [basic.stc.inherit]/1, [class.dtor]/14 and [basic.life]/6–7.
// The later sibling has been destroyed. Its storage lasts through the
// observer's destructor. Only addresses are used, never the dead value.
pub const SHAPES: u8 = 12;

pub fn retained(kind: u8, a: u8, k: u8, heap: bool) -> (String, u8) {
    let step = k + 1;
    // A later element publishes its address, then throws. Only the
    // completed prefix may observe the address during rollback.
    if kind >= 10 {
        let decl = if kind == 10 {
            "E a[2]{{p,n,false},{p,n,true}};"
        } else {
            "Holder h{{{p,n,false},{p,n,true}}};"
        };
        let cmp = if heap {
            "saved==&*saved"
        } else {
            "&*saved==saved"
        };
        return (
            format!(
                "struct E {{
  E*& saved; int& out;
  E(E*& p,int& x,bool fail):saved(p),out(x){{if(fail){{saved=this;throw 1;}}}}
  ~E(){{if({cmp}) out+={step}; else out=150;}}
}};
struct Holder {{ E a[2]; }};
int main(){{E* p=nullptr;int n={a};try{{{decl}}}catch(int){{return n;}}return 255;}}"
            ),
            a + step,
        );
    }
    let slot = k % 2;
    let run = if heap {
        "D* p=new D(log); delete p;"
    } else {
        "{D obj(log);}"
    };
    // The observer must run after B. A missing destructor, wrong identity
    // or wrong order cannot produce the expected value (at most 76).
    let seen = a + match kind {
        4..=6 => 0,
        7 => 4,
        _ => 2,
    };
    let check =
        |predicate: &str| format!("if(out=={seen} && ({predicate})) out+={step}; else out=150;");
    let source = match kind {
        0..=2 => {
            // Same-type indirection, a reference bound while the target's
            // storage is reserved, and a pointer-only equality control.
            let (fields, init, body) = match kind {
                0 => ("B* p;", "nullptr", check("&*p==p")),
                1 => ("B& r; B* p;", "b,nullptr", check("&r==p")),
                _ => ("B* p;", "nullptr", format!("B* q=p; {}", check("q==p"))),
            };
            format!(
                "struct A {{{fields} int& out; ~A(){{{body}}}}};
struct D {{A first; B b;
  D(int& x):first{{{init},x}},b{{x}}{{first.p=&b;}}
}};"
            )
        }
        3 => {
            // The source D is still being destroyed. No intervening
            // derived class separates D from the direct target B.
            let body = check("convert(owner)==saved");
            format!(
                "struct D; B* convert(D*);
struct A {{D* owner; B* saved; int& out; ~A(){{{body}}}}};
struct D:A,B {{D(int& x):A{{this,nullptr,x}},B{{x}}{{saved=this;}}}};
B* convert(D* d){{return d;}}"
            )
        }
        4 => {
            // [class.cdtor]/3. The direct member belongs to D, whose
            // destructor has not yet returned. Do not read the scalar.
            let body = check("address(owner)==saved");
            format!(
                "struct D; int* address(D*);
struct A {{D* owner; int* saved; int& out; ~A(){{{body}}}}};
struct D {{A first; int n;
  D(int& x):first{{this,nullptr,x}},n(0){{first.saved=&n;}}
}};
int* address(D* d){{return &d->n;}}"
            )
        }
        5 => {
            // Pick an element before teardown. Only same-address
            // indirection is tested afterwards, with no pointer arithmetic.
            let body = check("&*saved==saved");
            format!(
                "struct A {{int* saved; int& out; ~A(){{{body}}}}};
struct D {{A first; int cells[2];
  D(int& x):first{{nullptr,x}},cells{{1,2}}{{first.saved=&cells[{slot}];}}
}};"
            )
        }
        6 => {
            // A pointer to the entire array has a distinct type and extent.
            let body = check("same(owner,saved)");
            format!(
                "struct D; bool same(D*,int (*)[2]);
struct A {{D* owner; int (*saved)[2]; int& out; ~A(){{{body}}}}};
struct D {{A first; int cells[2];
  D(int& x):first{{this,nullptr,x}},cells{{1,2}}{{first.saved=&cells;}}
}};
bool same(D* d,int (*p)[2]){{return &d->cells==p;}}"
            )
        }
        7 => {
            let body = check("&*saved==saved");
            format!(
                "struct A {{B* saved; int& out; ~A(){{{body}}}}};
struct D {{A first; B cells[2];
  D(int& x):first{{nullptr,x}},cells{{{{x}},{{x}}}}{{first.saved=&cells[{slot}];}}
}};"
            )
        }
        8 => {
            let body = check("address(owner)==saved");
            format!(
                "struct D; B* address(D*);
struct A {{D* owner; B* saved; int& out; ~A(){{{body}}}}};
struct D {{A first; B b;
  D(int& x):first{{this,nullptr,x}},b{{x}}{{first.saved=&b;}}
}};
B* address(D* d){{return &d->b;}}"
            )
        }
        9 => {
            // [except.ctor]. Unwind the two completed siblings before
            // releasing storage. The complete object's destructor is skipped.
            let body = check("&*saved==saved");
            format!(
                "struct A {{B* saved; int& out; ~A(){{{body}}}}};
struct D {{A first; B b;
  D(int& x):first{{nullptr,x}},b{{x}}{{first.saved=&b;throw 1;}}
  ~D(){{first.out=150;}}
}};"
            )
        }
        _ => unreachable!(),
    };
    let main = if kind == 9 {
        format!("try{{{run}}} catch(int){{return log;}} return 255;")
    } else {
        format!("{run} return log;")
    };
    (
        format!(
            "struct B {{int& log; ~B(){{log+=2;}}}};
{source}
int main(){{int log={a}; {main}}}"
        ),
        seen + step,
    )
}

// Lean only. None of the negative programs is a native oracle.
pub fn invalid() -> Vec<(String, &'static str)> {
    let mut cases = Vec::new();
    for action in ["int n=p->n;", "p->n=42;", "p->read();", "int* q=&p->n;"] {
        cases.push(format!(
            "struct B {{int n; int read(){{return 42;}} ~B(){{}}}};
struct A {{B* p; ~A(){{{action}}}}};
struct D {{A a; B b;}};
int main(){{D d{{{{nullptr}},{{1}}}}; d.a.p=&d.b;}}"
        ));
    }
    cases.extend([
        // An address saved by a throwing element cannot be used to read
        // the element from the earlier sibling's destructor.
        "struct E { E*& saved; int n;
  E(E*& p,bool fail):saved(p),n(1){if(fail){saved=this;throw 1;}}
  ~E(){int x=saved->n;}
};
int main(){E* p=nullptr;try{E a[2]{{p,false},{p,true}};}catch(int){}}"
            .into(),
        // A saved element address does not authorize a member read.
        "struct B {int n; ~B(){}};
struct A {B* p; ~A(){int n=p->n;}};
struct D {A a; B cells[2];};
int main(){D d{{nullptr},{{1},{2}}}; d.a.p=&d.cells[1];}"
            .into(),
        // The source of a base conversion has finished destruction.
        "struct V {}; struct B:V {~B(){}}; V* convert(B* p){return p;}
struct A {B* p; ~A(){convert(p);}}; struct D {A a; B b;};
int main(){D d{{nullptr},{}}; d.a.p=&d.b;}"
            .into(),
        // The source still exists, but the intermediate B has ended.
        "struct D; struct V {}; struct B:V {~B(){}}; V* convert(D*);
struct A {D* p; ~A(){convert(p);}}; struct D:A,B {D():A{this}{}};
V* convert(D* p){return p;} int main(){D d;}"
            .into(),
        // The complete object's storage is gone.
        "struct B {int n; ~B(){}}; struct D {B b;};
int main(){B* p; {D d{{42}}; p=&d.b;} return p->n;}"
            .into(),
    ]);
    cases
        .into_iter()
        .map(|s| (s, "outside its lifetime"))
        .collect()
}

// N4861 [except.throw]/3–5, [except.handle]/3–8,15–16, [expr.throw],
// [except.ctor]. All thrown classes have a public implicit copy constructor.
// No exception_ptr, catch by value, inheritance or named class operands.
pub const SHAPES: u8 = 16;

/// For ordered cleanup, the log starts at zero. Each destructor adds its
/// weight by n = 2*n + weight. At most three objects contribute, so the
/// trace plus a fits in a byte. The value 255 marks a failed check.
pub fn class_exceptions(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    let first = k + 1;
    let second = first + 10;
    let guard = first + 20;
    let ctor = if flag {
        "E(int* x, int y) noexcept : n(x), v(y) {}"
    } else {
        ""
    };
    let make = |v| {
        if flag {
            format!("E(&n,{v})")
        } else {
            format!("E{{&n,{v}}}")
        }
    };
    let e = make(first);
    let other = make(second);
    let g = "struct G { int& n; int v; ~G() { n=2*n+v; } };";
    let ty = format!("struct E {{ int* n; int v; {ctor} ~E() {{ *n=2*(*n)+v; }} }};");
    let main = |body: &str| format!("{ty}\nint main() {{\n  int n=0;\n  {body}\n}}");
    match kind {
        0 => {
            let arm = if flag {
                format!("catch (E& x) {{ x.v+={first}; return x.v; }}")
            } else {
                format!("catch (const E& x) {{ return x.v+{first}; }}")
            };
            (
                format!(
                    "struct E {{ int v; }};
int main() {{ try {{ throw E{{{a}}}; }} {arm} catch (...) {{ return 255; }} }}"
                ),
                a + first,
            )
        }
        1 => (
            main(&format!(
                "try {{ throw {e}; }}
  catch (E& x) {{ if (x.n!=&n || n!=0) return 255; x.v+={a}; }}
  return n;"
            )),
            a + first,
        ),
        2 => (
            format!(
                "struct F {{ int v; }};\n{}",
                main(&format!(
                    "try {{ throw {e}; }}
  catch (F&) {{ return 255; }}
  catch (...) {{ n+={a}; }}
  return n;"
                ))
            ),
            2 * a + first,
        ),
        // The try-local guard is gone on entry. The handler-local guard
        // is destroyed before the exception object.
        3 => (
            format!(
                "{g}\n{}",
                main(&format!(
                    "try {{ G before{{n,{guard}}}; throw {e}; }}
  catch (...) {{ if (n!={guard}) return 255; G after{{n,{second}}}; }}
  return n+{a};"
                ))
            ),
            4 * guard + 2 * second + first + a,
        ),
        4 => (
            main(&format!(
                "E* p=nullptr;
  try {{
    try {{ throw {e}; }} catch (E& x) {{ p=&x; x.v+={a}; throw; }}
  }} catch (const E& y) {{
    if (&y!=p || n!=0 || y.v!={first}+{a}) return 255;
  }}
  return n;"
            )),
            first + a,
        ),
        // The nearest active handler is found across a function boundary.
        5 => (
            format!(
                "void again() {{ throw; }}\n{}",
                main(&format!(
                    "try {{
    try {{ throw {e}; }} catch (...) {{ again(); }}
  }} catch (E& x) {{ if (n!=0) return 255; x.v+={a}; }}
  return n;"
                ))
            ),
            first + a,
        ),
        // Two active handlers refer to one exception. Its lifetime must
        // extend past the end of the inner handler.
        6 => (
            main(&format!(
                "try {{ throw {e}; }} catch (E& x) {{
    try {{ throw; }} catch (E& y) {{
      if (&y!=&x) return 255;
      y.v+={a};
    }}
    if (n!=0 || x.v!={first}+{a}) return 255;
    ++x.v;
  }}
  return n;"
            )),
            first + a + 1,
        ),
        // A fresh exception of the same type has its own identity. The
        // outer handler becomes current again when the inner one exits.
        7 => (
            main(&format!(
                "E* p=nullptr;
  try {{
    try {{ throw {e}; }} catch (E& x) {{
      p=&x;
      try {{ throw {other}; }} catch (E& y) {{ if (&x==&y) return 255; }}
      throw;
    }}
  }} catch (E& z) {{ if (&z!=p || n!={second}) return 255; z.v+={a}; }}
  return n;"
            )),
            2 * second + first + a,
        ),
        // A new throw exits the old handler. Both its local guard and
        // the old exception are destroyed before the next handler starts.
        8 => (
            format!(
                "{g}\n{}",
                main(&format!(
                    "try {{
    try {{ throw {e}; }} catch (E&) {{ G local{{n,{guard}}}; throw {other}; }}
  }} catch (const E& y) {{
    if (n!=2*{guard}+{first} || y.v!={second}) return 255;
  }}
  return n+{a};"
                ))
            ),
            4 * guard + 2 * first + second + a,
        ),
        // Mix class and int handlers in both directions. A rethrow
        // must recover the original exception even after nested cleanup.
        9 => (
            main(&format!(
                "try {{
    try {{ throw {e}; }} catch (E& x) {{
      try {{ throw {a}; }} catch (int& i) {{ x.v+=i; }}
      throw;
    }}
  }} catch (const E& y) {{ if (n!=0 || y.v!={first}+{a}) return 255; }}
  return n;"
            )),
            first + a,
        ),
        10 => (
            main(&format!(
                "int* p=nullptr;
  try {{
    try {{ throw {a}; }} catch (int& x) {{
      p=&x;
      try {{ throw {e}; }} catch (...) {{}}
      x+=n;
      throw;
    }}
  }} catch (int& y) {{ if (&y!=p) return 255; return y; }}"
            )),
            first + a,
        ),
        // The return expression is evaluated before the handler's cleanup.
        11 => (
            format!(
                "{g}
{ty}
int get(int& n) {{
  try {{ throw {e}; }} catch (const E& x) {{ G local{{n,{guard}}}; return n+x.v; }}
}}
int main() {{ int n=0; int saved=get(n); return n+saved+{a}; }}"
            ),
            2 * guard + 2 * first + a,
        ),
        12 => (
            main(&format!(
                "for (int i=0; i<3; ++i) {{
    try {{ throw {e}; }} catch (...) {{
      if (i==0) continue;
      if (n!={first}) return 255;
      break;
    }}
    return 255;
  }}
  return n+{a};"
            )),
            3 * first + a,
        ),
        // The constructor body sees initialized scalar fields. Throwing
        // from the body prevents the complete object's destructor.
        13 => {
            let init = if flag { "E(&n)" } else { "E{&n}" };
            (
                format!(
                    "struct E {{
  int* p; int v;
  E(int* x) : p(x), v({first}) {{ *p=v; throw {a}; }}
  ~E() {{ *p=100; }}
}};
int main() {{
  int n=0;
  try {{ throw {init}; }}
  catch (E&) {{ return 255; }}
  catch (int& x) {{ return n+x; }}
}}"
                ),
                first + a,
            )
        }
        // Argument evaluation fails before constructor entry. In the
        // aggregate form only the pointer member has been initialized.
        // The completed guard in fail() is destroyed in both cases.
        14 => {
            let init = if flag {
                "E(&n,fail(n))"
            } else {
                "E{&n,fail(n)}"
            };
            (
                format!(
                    "{g}
{ty}
int fail(int& n) {{ G local{{n,{guard}}}; throw {a}; }}
int main() {{
  int n=0;
  try {{ throw {init}; }}
  catch (E&) {{ return 255; }}
  catch (int& x) {{ return n+x+{first}; }}
}}"
                ),
                guard + a + first,
            )
        }
        // A same-type prvalue initializes the exception object directly.
        // Compare the published address only while the handler is active.
        15 => {
            let init = if flag { "E(&n,p)" } else { "E{&n,p}" };
            (
                format!(
                    "struct E {{
  int* n;
  E(int* x, E*& saved) noexcept : n(x) {{ saved=this; }}
  ~E() {{ *n+={first}; }}
}};
int main() {{
  int n={a}; E* p=nullptr;
  try {{ throw {init}; }} catch (const E& x) {{ if (&x!=p) return 255; }}
  return n;
}}"
                ),
                a + first,
            )
        }
        _ => unreachable!(),
    }
}

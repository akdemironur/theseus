// N4861 [intro.execution]/10–11, [expr.call]/8, [conv.lval]/3,
// [dcl.init.ref]/5 and [conv.integral]. The sibling h can run on either
// side of the read between g and f. An int const& is read inside f.
// As arguments of one outer call, f(g(...)) and h(...) stay indivisible
// with respect to one another.
pub const SHAPES: u8 = 12;

fn expression(left: &str, right: &str, paired: bool, reverse: bool) -> String {
    let (x, y) = if reverse {
        (right, left)
    } else {
        (left, right)
    };
    if paired {
        format!("pair({x},{y})")
    } else {
        format!("{x} + {y}")
    }
}

const PAIR: &str = "int pair(int x, int y) { return x+y; }";

// Both helpers advance the same pointer exactly once. Record the
// destination of each store, including whether f overwrites h's marker
// through an already captured pointer. The index never exceeds two.
fn pointer_case(kind: u8, offset: u8, reverse: bool) -> (String, Vec<u8>) {
    let paired = kind == 11;
    let reference = kind == 10;
    let param = if reference { "int* const&" } else { "int*" };
    let helper = if paired { PAIR } else { "" };
    let expr = expression("f(g(p))", "h(p)", paired, reverse);
    let source = format!(
        "int*& g(int*& p) {{ ++p; return p; }}
int f({param} p) {{ *p = 1; return 0; }}
int h(int*& p) {{ *p = 2; ++p; return 0; }}
{helper}
int main() {{
  int a[3] = {{}};
  int* p = &a[0];
  int n = {expr};
  return 9*a[0] + 3*a[1] + a[2] + n + {offset};
}}"
    );
    // g,f,h leaves [0,2,0]. h,g,f leaves [2,0,1]. Running h between
    // g and f leaves [0,2,1] unless the pointer was already copied, in
    // which case f writes through the old pointer and leaves [0,1,0].
    let words: &[u8] = if paired {
        &[6, 19]
    } else if reference {
        &[6, 7, 19]
    } else {
        &[3, 6, 7, 19]
    };
    (source, words.iter().map(|x| x + offset).collect())
}

pub fn converted_calls(kind: u8, a: u8, k: u8, toggle: bool) -> (String, Vec<u8>) {
    let offset = a + k;
    if kind >= 9 {
        assert!(kind < SHAPES);
        return pointer_case(kind, offset, toggle);
    }
    let paired = kind >= 6;
    let throwing = (3..6).contains(&kind) || (paired && toggle);
    let (g, h) = if toggle { (2, 1) } else { (1, 2) };
    // The signed state accumulates two base-three digits in magnitude.
    // The unsigned parameter receives a negative value modulo 2^32.
    // Its magnitude is at most 1708, so 0u-x converts back exactly.
    let (param, op, sign, capture) = match kind % 3 {
        0 => ("int", "+", "", "int n=x;"),
        1 => ("const int&", "+", "", "int n=x;"),
        _ => (
            "unsigned int",
            "-",
            "-",
            "if (x<100u) return 255; int n=0u-x;",
        ),
    };
    let action = if throwing { "throw n;" } else { "return n;" };
    let helper = if paired { PAIR } else { "" };
    let expr = expression("f(g(i))", "h(i)", paired, toggle);
    let report = format!("return 10*(({sign}i)%9) + n%9 + {offset};");
    let body = if throwing {
        format!("try {{ return {expr}; }} catch (int n) {{ {report} }}")
    } else {
        format!("int n={expr}; {report}")
    };
    let source = format!(
        "int& g(int& i) {{ i *= 3; i {op}= {g}; return i; }}
int f({param} x) {{ {capture} {action} }}
int h(int& i) {{ i *= 3; i {op}= {h}; return 0; }}
{helper}
int main() {{
  int i = {sign}{};
  {body}
}}",
        3 * a
    );
    // The tens digit gives the final state and the units digit gives
    // f's input, both reduced modulo 9 to remove the initial prefix.
    let gh = 3 * g + h;
    let hg = 3 * h + g;
    let first = if throwing { g } else { gh };
    let mut cases = vec![10 * first + g, 11 * hg]; // f before h, or h before g
    if !paired {
        cases.push(11 * gh); // g, h, read, f
        if throwing && kind % 3 != 1 {
            // For a returning f this coincides with the first case.
            cases.push(10 * gh + g); // g, read, h, f
        }
    }
    cases.sort_unstable();
    (source, cases.into_iter().map(|n| n + offset).collect())
}

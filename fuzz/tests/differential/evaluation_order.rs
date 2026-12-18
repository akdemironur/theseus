// N4861 [intro.execution]/10–11, [conv.lval], [expr.call]/8. All writes
// are in separate function executions, ordered w.r.t. each outside read.
// No operand of a built-in arithmetic operator writes directly to x.
pub const SHAPES: u8 = 9;

fn sum(left: &str, right: &str, reverse: bool) -> String {
    if reverse {
        format!("{right} + {left}")
    } else {
        format!("{left} + {right}")
    }
}

pub fn defined(kind: u8, a: u8, k: u8, reverse: bool) -> (String, Vec<u8>) {
    // Distinct, nonzero markers. The initial x is never read as the result
    // of g or r. Even the weighted two-load score is at most 99.
    let g = 1 + 2 * (a % 5);
    let h = 2 + 2 * (k % 4);
    let left = format!("int& g(int& x) {{ x = {g}; return x; }}");
    let right = format!("int& r(int& x) {{ x = {h}; return x; }}");
    let write = format!("int h(int& x) {{ x = {h}; return 0; }}");
    let (helpers, body, results) = match kind {
        0 | 1 => {
            // h can overwrite x between the return and the read, including
            // when the read initializes the by-value parameter of id.
            let (expr, id) = if kind == 0 {
                ("g(x)", "")
            } else {
                ("id(g(x))", "\nint id(int x) { return x; }")
            };
            (
                format!("{left}\n{write}{id}"),
                format!("return {};", sum(expr, "h(x)", reverse)),
                vec![g, h],
            )
        }
        2 => (
            // Each read follows its own write. Both reads can see the last
            // writer, but they cannot both see the other writer.
            format!("{left}\n{right}"),
            format!("return {};", sum("g(x)", "10 * r(x)", reverse)),
            vec![11 * g, g + 10 * h, 11 * h],
        ),
        3 | 4 => {
            // The outside read can occur before, between or after the two
            // calls, even if [expr.comma] orders the calls themselves.
            let delta = 1 + k;
            let (inner, value) = if kind == 3 {
                ("(inc(x) + inc(x))", 2)
            } else {
                ("(inc(x), inc(x))", 1)
            };
            let base = a + value;
            (
                format!("int inc(int& x) {{ x += {delta}; return 1; }}"),
                format!("return {};", sum("x", inner, reverse)),
                vec![base, base + delta, base + 2 * delta],
            )
        }
        5 => {
            // Initializing either parameter completes before the other's
            // initialization starts, including the lvalue-to-rvalue load.
            let args = if reverse { "r(x), g(x)" } else { "g(x), r(x)" };
            (
                format!("{left}\n{right}\nint pair(int a, int b) {{ return a + b; }}"),
                format!("return pair({args});"),
                vec![g + h],
            )
        }
        6 => {
            let (expr, last) = if reverse {
                ("r(x), g(x)", g)
            } else {
                ("g(x), r(x)", h)
            };
            (
                format!("{left}\n{right}"),
                format!("return ({expr});"),
                vec![last],
            )
        }
        7 => {
            // [expr.log.and], [expr.log.or]. Check the final store too,
            // so evaluating a skipped operand is observable.
            let (op, score) = if reverse {
                ("||", 10 * g + 1)
            } else {
                ("&&", 10 * h)
            };
            (
                format!("{left}\n{write}"),
                format!("int b = g(x) {op} h(x); return 10 * x + b;"),
                vec![score],
            )
        }
        8 => {
            // [expr.shift] sequences the left read before h writes x.
            // Shifting a positive value by zero preserves the left value.
            let op = if reverse { ">>" } else { "<<" };
            (
                format!("{left}\n{write}"),
                format!("return g(x) {op} h(x);"),
                vec![g],
            )
        }
        _ => unreachable!(),
    };
    (
        format!("{helpers}\nint main() {{ int x = {a}; {body} }}"),
        results,
    )
}

// N4861 [intro.execution]/10–11 and [expr.call]/8. The modifications to i
// are inside non-overlapping function bodies. Passing i by reference does
// not read its value. Each child completes before its parent can run.
pub const SHAPES: u8 = 10;

#[derive(Clone, Copy)]
enum Chains {
    Pair,        // g -> f, h
    TwoPairs,    // g -> f, j -> h
    PairPlusTwo, // g -> f, h, j
    Triple,      // j -> g -> f, h
}

// Read candidate exit codes as fixed-width base-four words. Accept a word
// exactly when all required digits occur and the child precedences hold.
// This never schedules calls or evaluates a C++ expression.
fn allowed(chains: Chains, [g, f, h, j]: [u8; 4]) -> Vec<u8> {
    let last = if matches!(chains, Chains::Pair) {
        63
    } else {
        255
    };
    let results: Vec<_> = (0u8..=last)
        .filter(|&n| {
            let digits = [n >> 6, (n >> 4) & 3, (n >> 2) & 3, n & 3];
            let word = if last == 63 {
                &digits[1..]
            } else {
                &digits[..]
            };
            let position = |d| word.iter().position(|&x| x == d);
            let (Some(g), Some(f), Some(h)) = (position(g), position(f), position(h)) else {
                return false;
            };
            if g >= f {
                return false;
            }
            match chains {
                Chains::Pair => true,
                Chains::TwoPairs => position(j).is_some_and(|j| j < h),
                Chains::PairPlusTwo => position(j).is_some(),
                Chains::Triple => position(j).is_some_and(|j| j < g),
            }
        })
        .collect();
    let count = match chains {
        Chains::Pair => 3,
        Chains::TwoPairs => 6,
        Chains::PairPlusTwo => 12,
        Chains::Triple => 4,
    };
    assert_eq!(results.len(), count);
    results
}

fn pair(child: char, parent: char, a: u8, b: u8, value: i16, pointer: bool) -> String {
    let (ty, out, target) = if pointer {
        ("int*", "&i", "*i")
    } else {
        ("int&", "i", "i")
    };
    format!(
        "{ty} {child}(int& i) {{ i *= 4; i += {a}; return {out}; }}
int {parent}({ty} i) {{ {target} *= 4; {target} += {b}; return {value}; }}"
    )
}

pub fn nested_calls(kind: u8, a: u8, k: u8, pointer: bool) -> (String, Vec<u8>) {
    let digits = [1, 2, 3, 0].map(|n| (n + a + k) % 4);
    let [g, f, h, j] = digits;
    // The result of the expression checks the source grouping separately
    // from the order of effects. All three return values are distinct.
    let x = 80 + i16::from(a);
    let y = 10 + i16::from(k);
    let z = 1 + i16::from(a % 8);
    let (chains, expr, value) = match kind {
        0 => (Chains::Pair, "f(g(i)) + h(i)", x + y),
        1 => (Chains::Pair, "h(i) - f(g(i))", y - x),
        2 => (Chains::TwoPairs, "f(g(i)) + h(j(i))", x + y),
        3 => (Chains::TwoPairs, "f(g(i)) - h(j(i))", x - y),
        4 => (Chains::PairPlusTwo, "(f(g(i)) + h(i)) + j(i)", x + y + z),
        5 => (Chains::PairPlusTwo, "(f(g(i)) - h(i)) - j(i)", x - y - z),
        6 => (Chains::PairPlusTwo, "f(g(i)) - (h(i) - j(i))", x - y + z),
        7 => (Chains::PairPlusTwo, "h(i) - (j(i) - f(g(i)))", x + y - z),
        8 => (Chains::Triple, "f(g(j(i))) + h(i)", x + y),
        9 => (Chains::Triple, "f(g(j(i))) - h(i)", x - y),
        _ => unreachable!(),
    };
    let left = pair('g', 'f', g, f, x, pointer);
    let single = format!("int h(int& i) {{ i *= 4; i += {h}; return {y}; }}");
    let rest = match chains {
        Chains::Pair => single,
        // One child produces a pointer, the other an lvalue. Each parent
        // must receive the result of its own child in every schedule.
        Chains::TwoPairs => pair('j', 'h', j, h, y, !pointer),
        Chains::PairPlusTwo => {
            format!("{single}\nint j(int& i) {{ i *= 4; i += {j}; return {z}; }}")
        }
        Chains::Triple => format!("{single}\nint& j(int& i) {{ i *= 4; i += {j}; return i; }}"),
    };
    let source = format!(
        "{left}
{rest}
int main() {{
  int i = 0;
  int n = {expr};
  return n == {value} ? i : 255;
}}"
    );
    (source, allowed(chains, digits))
}

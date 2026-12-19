//! A bounded list is the entire oracle. No physical index arithmetic.
use ephyra::{Gen, gens};
use std::collections::VecDeque;
use std::fmt::Write;

// Some = push (true uses an lvalue). None = observe, popping first if possible.
pub type Case = (u8, Vec<(bool, Option<i16>)>);

pub fn cases() -> impl Gen<Value = Case> {
    (
        gens::int(1..=4),
        gens::vec((gens::bool(), gens::option(gens::int(i16::MIN..=i16::MAX)))).len(1..=6),
    )
}

pub fn valid((cap, ops): &Case) -> bool {
    (1..=4).contains(cap) && (1..=6).contains(&ops.len())
}

pub fn weight((cap, ops): &Case) -> u64 {
    u64::from(*cap)
        + ops
            .iter()
            .map(|(b, v)| 1 + u64::from(*b) + v.map_or(0, |n| 1 + u64::from(n.unsigned_abs())))
            .sum::<u64>()
}

pub fn shape((cap, ops): &Case) -> (u8, Vec<Option<bool>>) {
    (*cap, ops.iter().map(|(b, v)| v.map(|_| *b)).collect())
}

fn observe(out: &mut String, xs: &VecDeque<i16>, cap: usize) {
    let n = xs.len();
    assert!(n <= cap && cap <= 4);
    writeln!(out, "  {{").unwrap();
    writeln!(
        out,
        "    if (r.size() != {n} || r.capacity() != {cap}) return 2;"
    )
    .unwrap();
    writeln!(
        out,
        "    if (r.empty() != {} || r.full() != {}) return 3;",
        n == 0,
        n == cap
    )
    .unwrap();
    if let (Some(x), Some(y)) = (xs.front(), xs.back()) {
        writeln!(
            out,
            "    if (r.front() != {x} || r.back() != {y}) return 4;"
        )
        .unwrap();
    }
    writeln!(out, "    int count = 0; int sum = 0;").unwrap();
    writeln!(out, "    for (auto it = r.begin(); it != r.end(); ++it) {{").unwrap();
    writeln!(out, "      if (count >= {n}) return 5;").unwrap();
    let mut expected = 0;
    for (i, &x) in xs.iter().enumerate() {
        writeln!(out, "      if (count == {i} && *it != {x}) return 6;").unwrap();
        expected += (i as i32 + 1) * i32::from(x);
    }
    writeln!(out, "      ++count; sum += count * *it;").unwrap();
    writeln!(out, "    }}").unwrap();
    writeln!(out, "    if (count != {n} || sum != {expected}) return 7;").unwrap();
    writeln!(out, "  }}").unwrap();
}

pub fn source(case: &Case) -> String {
    assert!(valid(case));
    let cap = usize::from(case.0);
    let mut xs = VecDeque::new();
    let mut out = format!(
        "#include <nonstd/ring_span.hpp>\nint main() {{\n  int a[{cap}] = {{}};\n  nonstd::ring_span<int> r(a, a + {cap});\n"
    );
    observe(&mut out, &xs, cap);
    for (i, &(lvalue, op)) in case.1.iter().enumerate() {
        if let Some(x) = op {
            if lvalue {
                writeln!(out, "  int x{i} = {x}; r.push_back(x{i});").unwrap();
                writeln!(out, "  if (x{i} != {x}) return 8;").unwrap();
            } else {
                writeln!(out, "  r.push_back({x});").unwrap();
            }
            xs.push_back(x);
            if xs.len() > cap {
                xs.pop_front();
            }
        } else if let Some(x) = xs.pop_front() {
            writeln!(out, "  if (r.pop_front() != {x}) return 1;").unwrap();
        }
        observe(&mut out, &xs, cap);
    }
    out + "  return 0;\n}\n"
}

pub const EMPTY: &str = "#include <nonstd/ring_span.hpp>
int main() {
    int data[1] = {};
    nonstd::ring_span<int> history(data, data + 1);
    return history.empty() ? 0 : 1;
}";

pub fn full(reject: bool) -> String {
    let want = if reject { 11 } else { 22 };
    format!(
        "#include <nonstd/ring_span.hpp>
int main() {{
    int data[1] = {{}};
    nonstd::ring_span<int> history(data, data + 1);
    int n = 11;
    history.push_back(n);
    history.push_back(22);
    return history.front() == {want} ? 0 : 1;
}}"
    )
}

pub fn boundaries() -> [Case; 2] {
    let l = |x| (true, Some(x));
    let r = |x| (false, Some(x));
    let pop = (false, None);
    [
        (1, vec![l(i16::MIN), r(i16::MAX), l(5), pop, r(3), pop]),
        (3, vec![r(1), l(1), l(-2), r(7), l(-4), pop]),
    ]
}

//! One translation unit per generated caller, with the example's definition.
//! Inputs describe three disjoint slices. The outer slices need no data
//! choices because their values are determined by their position.
use ephyra::{Gen, gens};
use std::fmt::Write;

// (prefix length, active values, suffix length, dynamic storage, second call).
pub type Case = (u8, Vec<i32>, u8, bool, bool);

pub fn cases() -> impl Gen<Value = Case> {
    (
        gens::int(0..=2),
        gens::vec(gens::int(i32::MIN..=i32::MAX)).len(0..=7),
        gens::int(0..=2),
        gens::bool(),
        gens::bool(),
    )
}

pub fn valid((left, xs, right, _, _): &Case) -> bool {
    *left <= 2 && xs.len() <= 7 && *right <= 2
}

pub fn shape((left, xs, right, heap, twice): &Case) -> (bool, bool, usize) {
    let n = usize::from(*left + *right) + xs.len();
    (*heap, *twice, n.max(usize::from(!heap)))
}

pub fn weight((left, xs, right, heap, twice): &Case) -> u64 {
    u64::from(*left + *right)
        + xs.iter()
            .map(|x| 1 + u64::from(x.unsigned_abs()))
            .sum::<u64>()
        + u64::from(*heap)
        + u64::from(*twice)
}

fn literal(n: i32) -> String {
    if n == i32::MIN {
        "(-2147483647 - 1)".into()
    } else {
        n.to_string()
    }
}

pub fn source(case: &Case, predict_identity: bool) -> String {
    assert!(valid(case));
    let (left, xs, right, heap, twice) = case;
    let definition = include_str!("../../../examples/library/reverse.cpp")
        .split_once("int main()")
        .expect("missing reference caller")
        .0;
    let mut initial: Vec<_> = (0..*left).map(|i| -200 - i32::from(i)).collect();
    initial.extend(xs);
    initial.extend((0..*right).map(|i| 200 + i32::from(i)));
    // C++ requires a positive automatic extent. Empty new[] is valid.
    if initial.is_empty() && !heap {
        initial.push(200);
    }
    let offset = usize::from(*left);
    let n = xs.len();
    let extent = shape(case).2;
    assert_eq!(initial.len(), extent);
    assert!(offset + n <= extent && extent <= 11);
    let mut reversed = initial.clone();
    if !predict_identity {
        // The oracle uses list order, independent of the shrinking loop.
        reversed[offset..offset + n].reverse();
    }

    let init = initial
        .iter()
        .copied()
        .map(literal)
        .collect::<Vec<_>>()
        .join(", ");
    let (decl, release) = if *heap {
        (format!("int* a = new int[{extent}]"), "delete[] a; ")
    } else {
        (format!("int a[{extent}] = "), "")
    };
    let mut out = format!("{definition}int main() {{\n  {decl}{{{init}}};\n  int frame = 42;\n");
    let mut error = 0;
    for expected in [&reversed, &initial]
        .into_iter()
        .take(1 + usize::from(*twice))
    {
        writeln!(out, "  reverse(a + {offset}, {n});").unwrap();
        for (i, value) in expected.iter().copied().enumerate() {
            error += 1;
            writeln!(
                out,
                "  if (a[{i}] != {}) {{ {release}return {error}; }}",
                literal(value)
            )
            .unwrap();
        }
        error += 1;
        writeln!(out, "  if (frame != 42) {{ {release}return {error}; }}").unwrap();
    }
    writeln!(out, "  {release}return 0;\n}}").unwrap();
    out
}

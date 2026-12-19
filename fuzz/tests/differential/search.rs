//! The two generated clients each call one implementation of the same
//! first-match specification on a subrange of a fully initialized array.
use ephyra::{Gen, gens};

// Unsigned, four cells, values, endpoints, key, cell to observe afterwards.
pub type Case = (bool, bool, Vec<u8>, (u8, u8), u8, u8);

pub fn cases() -> impl Gen<Value = Case> {
    (
        gens::bool(),
        gens::bool(),
        gens::vec(gens::int(0..=3)).len(4..=4),
        (gens::int(0..=4), gens::int(0..=4)),
        gens::int(0..=4),
        gens::int(0..=3),
    )
}

pub fn shape((unsigned, four, _, (a, b), _, _): &Case) -> (bool, u8, u8, u8) {
    let n = if *four { 4 } else { 2 };
    let (i, j) = (a % (n + 1), b % (n + 1));
    (*unsigned, n, i.min(j), i.max(j))
}

pub fn valid(case: &Case) -> bool {
    let (_, n, first, last) = shape(case);
    let (_, _, xs, (a, b), key, watch) = case;
    xs.len() == 4
        && xs.iter().all(|x| *x <= 3)
        && *a <= 4
        && *b <= 4
        && *key <= 4
        && *watch <= 3
        && first <= last
        && last <= n
        && n as usize <= xs.len()
}

pub fn weight((u, four, xs, (a, b), key, watch): &Case) -> u64 {
    u64::from(*u)
        + u64::from(*four)
        + u64::from(a + b + key + watch)
        + xs.iter().map(|x| u64::from(*x)).sum::<u64>()
}

pub fn expected(case: &Case) -> u8 {
    let (_, _, first, last) = shape(case);
    let xs = &case.2[first as usize..last as usize];
    xs.iter()
        .position(|x| *x == case.4)
        .map_or(last, |k| first + k as u8)
}

pub fn source(case: &Case, method: &str) -> String {
    let (unsigned, n, first, last) = shape(case);
    let ty = if unsigned { "unsigned" } else { "int" };
    let literal = |x: &u8| {
        if unsigned {
            format!("{x}u")
        } else {
            (i32::from(*x) - 2).to_string()
        }
    };
    let values = case.2[..n as usize]
        .iter()
        .map(literal)
        .collect::<Vec<_>>()
        .join(", ");
    let key = literal(&case.4);
    let watch = case.5 % n;
    let original = literal(&case.2[watch as usize]);
    format!(
        "#include \"search.hpp\"\nint main() {{\n\
         {ty} a[{n}] = {{{values}}};\n\
         search::Range<{ty}> r{{{first}, {last}, {key}}};\n\
         unsigned result = search::{method}(a, r);\n\
         if (a[{watch}] != {original}) return 99;\n\
         return int(result);\n}}\n"
    )
}

pub fn boundaries() -> [Case; 5] {
    [
        (false, false, vec![0, 0, 0, 0], (2, 2), 0, 0),
        (true, false, vec![3, 3, 0, 0], (0, 2), 3, 1),
        (false, true, vec![1, 0, 2, 2], (1, 4), 2, 0),
        (true, true, vec![0, 1, 2, 3], (0, 4), 3, 2),
        (false, true, vec![0, 1, 2, 3], (0, 4), 4, 3),
    ]
}

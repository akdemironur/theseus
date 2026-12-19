//! Nonowning reference arrays. A slot stores one of two object identities.
//! Equal payloads do not collapse the objects. An alias kept by the caller
//! must remain valid across every exchange of two slot contents.
use ephyra::{Gen, gens};

// Tracked, four slots, referent values, slot identities, swaps, observed slot.
pub type Case = (bool, bool, (u8, u8), u8, u8, u8);

pub fn cases() -> impl Gen<Value = Case> {
    (
        gens::bool(),
        gens::bool(),
        (gens::int(0..=99), gens::int(0..=99)),
        gens::int(0..=15),
        gens::int(0..=3),
        gens::int(0..=3),
    )
}

pub fn valid(&(_, _, (x, y), ids, count, index): &Case) -> bool {
    x <= 99 && y <= 99 && ids < 16 && count <= 3 && index < 4
}

pub fn weight(&(tracked, four, (x, y), ids, count, index): &Case) -> u64 {
    u64::from(tracked) + u64::from(four) + u64::from(x + y + ids + count + index)
}

pub fn shape(&(tracked, four, _, ids, count, index): &Case) -> (bool, u8, u8, u8, u8) {
    let n = if four { 4 } else { 2 };
    (tracked, n, ids & ((1 << n) - 1), count, index % n)
}

pub fn render(case: &Case) -> (String, u8) {
    let (tracked, n, ids, count, index) = shape(case);
    let (x, y) = case.2;
    let (ty, referents, field) = if tracked {
        (
            "Tracked",
            format!("GrowthPlan plan;\nTracked x({x}, plan);\nTracked y({y}, plan);"),
            ".value",
        )
    } else {
        ("int", format!("int x = {x};\nint y = {y};"), "")
    };
    let mut slots: Vec<usize> = (0..n).map(|j| ((ids >> j) & 1).into()).collect();
    let pointers = slots
        .iter()
        .map(|i| ["&x", "&y"][*i])
        .collect::<Vec<_>>()
        .join(", ");
    let mut code = format!(
        "#include \"ref_array_instances.hpp\"\nint main() {{\n{referents}\n\
         {ty}* items[{n}]{{{pointers}}};\n\
         borrowed::RefArray<{ty}, {n}> a{{items}};\n\
         const {ty}& saved = a.at(0);\n\
         if (a.size() != {n}) return 100;\n"
    );
    let saved = slots[0];
    for _ in 0..count {
        slots.swap(0, usize::from(n - 1));
        code.push_str("borrowed::exchange_ends(a);\n");
    }
    for (j, owner) in slots.iter().enumerate() {
        code.push_str(&format!(
            "if (&a.at({j}) != &{}) return 101;\n",
            ["x", "y"][*owner]
        ));
    }
    let values = [x, y];
    if tracked {
        code.push_str("if (plan.destroyed != 0) return 102;\n");
    }
    code.push_str(&format!(
        "if (saved{field} != {}) return 103;\nreturn a.at({index}){field};\n}}\n",
        values[saved]
    ));
    (code, values[slots[usize::from(index)]])
}

pub fn boundaries() -> [Case; 4] {
    [
        (false, false, (7, 42), 2, 1, 0),
        (false, true, (3, 9), 8, 0, 3),
        (true, false, (2, 8), 0, 2, 1),
        (true, true, (9, 9), 12, 3, 2),
    ]
}

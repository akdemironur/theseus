//! Three stable addresses, two plans, and independent value transitions.
//! Shrinking changes values and directions, never an object's lifetime.
use super::allocation::{Event, Inventory, Kind};
use ephyra::{Gen, gens};
use std::fmt::Write;

pub type Case = (i16, i16, bool, Vec<(u8, u8)>);

pub fn cases() -> impl Gen<Value = Case> {
    (
        gens::int(-128..=127),
        gens::int(-128..=127),
        gens::bool(),
        gens::vec((gens::int(0..=2), gens::int(0..=2))).len(1..=5),
    )
}

pub fn valid((a, b, _, ops): &Case) -> bool {
    [a, b].iter().all(|v| (-128..=127).contains(*v))
        && (1..=5).contains(&ops.len())
        && ops.iter().all(|(i, j)| *i < 3 && *j < 3)
}

pub fn weight((a, b, high, ops): &Case) -> u64 {
    u64::from(a.unsigned_abs())
        + u64::from(b.unsigned_abs())
        + u64::from(*high)
        + ops
            .iter()
            .map(|(i, j)| 1 + u64::from(*i) + u64::from(*j))
            .sum::<u64>()
}

fn observe(text: &mut String, values: [i16; 3]) {
    for ((name, plan), v) in [("x", "p"), ("y", "p"), ("z", "q")].into_iter().zip(values) {
        writeln!(
            text,
            "  if ({name}->value != {v} || {name}->plan != &{plan}) return 1;"
        )
        .unwrap();
    }
}

pub fn render(case: &Case) -> (String, Vec<Event>) {
    assert!(valid(case));
    let (a, b, high, ops) = case;
    let start = if *high { i32::MAX - 1 } else { 0 };
    let mut text = format!(
        "#include \"mini_vector.hpp\"
int main() {{
  GrowthPlan p;
  GrowthPlan q;
  p.destroyed = {start};
  p.copies = 0;
  q.copies = 0;
  Tracked* x = new Tracked({a},p);
  Tracked* y = new Tracked(static_cast<Tracked&&>(*x));
  Tracked* z = new Tracked({b},q);
"
    );
    let mut ledger = Inventory::default();
    let names = ["x", "y", "z"];
    let ids = names.map(|_| ledger.acquire(Kind::Single));
    let mut values = [0, *a, *b];
    observe(&mut text, values);
    for &(i, j) in ops {
        let (i, j) = (usize::from(i), usize::from(j));
        let (dst, src) = (names[i], names[j]);
        writeln!(
            text,
            "  if (&(*{dst} = static_cast<Tracked&&>(*{src})) != {dst}) return 2;"
        )
        .unwrap();
        if i != j {
            values[i] = std::mem::take(&mut values[j]);
        }
        observe(&mut text, values);
    }
    writeln!(text, "  if (p.destroyed != {start} || q.destroyed != 0 || p.copies != 0 || q.copies != 0) return 3;").unwrap();
    let mut counts = [start, 0];
    for i in (0..3).rev() {
        ledger.release(ids[i]);
        let plan = usize::from(i == 2);
        counts[plan] = counts[plan].saturating_add(1);
        writeln!(
            text,
            "  delete {};\n  if (p.destroyed != {} || q.destroyed != {}) return 4;",
            names[i], counts[0], counts[1]
        )
        .unwrap();
    }
    text.push_str("  return 0;\n}\n");
    (text, ledger.complete())
}

//! Generate clients of the checked-in header, with an independent sequence
//! per queue. Every prefix runs in a new frame. Drain both sequences using
//! the API before looking at the physical slots after the borrow ends.
use ephyra::{Gen, gens};
use std::collections::VecDeque;
use std::fmt::Write;

// Right-hand queue? Some(value) for push, None for pop.
type Op = (bool, Option<i16>);
// Two positive capacities, leading offset, gap, and interleaved operations.
pub type Case = (u8, u8, u8, u8, Vec<Op>);

pub fn cases() -> impl Gen<Value = Case> {
    (
        gens::int(1..=4),
        gens::int(1..=4),
        gens::int(0..=2),
        gens::int(0..=2),
        gens::vec((gens::bool(), gens::option(gens::int(i16::MIN..=i16::MAX)))).len(1..=12),
    )
}

pub fn valid((a, b, left, gap, ops): &Case) -> bool {
    (1..=4).contains(a)
        && (1..=4).contains(b)
        && *left <= 2
        && *gap <= 2
        && (1..=12).contains(&ops.len())
}

pub fn weight((a, b, left, gap, ops): &Case) -> u64 {
    u64::from(a + b + left + gap)
        + ops
            .iter()
            .map(|(q, v)| 1 + u64::from(*q) + v.map_or(0, |n| 1 + u64::from(n.unsigned_abs())))
            .sum::<u64>()
}

pub fn shape(case: &Case) -> Vec<(bool, bool)> {
    case.4.iter().map(|(q, v)| (*q, v.is_some())).collect()
}

#[derive(Clone)]
struct Model {
    xs: [VecDeque<i16>; 2],
    out: [i16; 2],
    capacity: [usize; 2],
    start: [usize; 2],
    // Separate physical prediction. Never use these slots to predict a pop.
    cells: Vec<i16>,
    next: [usize; 2],
}

impl Model {
    fn new((a, b, left, gap, _): &Case) -> Self {
        let start = [usize::from(*left), usize::from(left + a + gap)];
        let extent = start[1] + usize::from(*b) + 1;
        let capacity = [usize::from(*a), usize::from(*b)];
        assert!(start[0] + capacity[0] <= start[1] && start[1] + capacity[1] < extent);
        Self {
            xs: Default::default(),
            out: [123, -123],
            capacity,
            start,
            cells: (0..extent).map(|i| 1000 + i as i16).collect(),
            next: start,
        }
    }

    fn operation(&mut self, text: &mut String, (right, value): Op) {
        let q = usize::from(right);
        let (call, success) = match value {
            Some(x) => {
                let room = self.xs[q].len() < self.capacity[q];
                if room {
                    self.xs[q].push_back(x);
                    self.cells[self.next[q]] = x;
                    self.next[q] += 1;
                    if self.next[q] == self.start[q] + self.capacity[q] {
                        self.next[q] = self.start[q];
                    }
                }
                (format!("q{q}.try_push({x})"), room)
            }
            None => {
                let popped = self.xs[q].pop_front();
                if let Some(x) = popped {
                    self.out[q] = x;
                }
                (format!("q{q}.try_pop(out{q})"), popped.is_some())
            }
        };
        let reject = if success { "!" } else { "" };
        writeln!(text, "      if ({reject}{call}) return 1;").unwrap();
        for i in 0..2 {
            writeln!(
                text,
                "      if (out{i} != {} || q{i}.size() != {}) return 2;",
                self.out[i],
                self.xs[i].len()
            )
            .unwrap();
        }
    }

    fn drain(mut self, text: &mut String) {
        for q in 0..2 {
            // End with an empty retry, checking unchanged output.
            for _ in 0..=self.xs[q].len() {
                self.operation(text, (q == 1, None));
            }
        }
    }
}

pub fn source(case: &Case) -> String {
    assert!(valid(case));
    let mut model = Model::new(case);
    let init = model
        .cells
        .iter()
        .map(i16::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let mut text = format!(
        "#include \"queue.hpp\"\nint run(int prefix) {{\n  int data[] = {{{init}}};\n  {{\n"
    );
    for i in 0..2 {
        writeln!(text, "    int out{i} = {};", model.out[i]).unwrap();
        writeln!(
            text,
            "    IntQueue q{i}(data + {}, {});",
            model.start[i], model.capacity[i]
        )
        .unwrap();
        writeln!(text, "    if (q{i}.size() != 0) return 3;").unwrap();
    }
    let mut released = String::new();
    let mut main = String::from("int main() {\n");
    for (i, &op) in case.4.iter().enumerate() {
        let k = i + 1;
        writeln!(text, "    if (prefix >= {k}) {{").unwrap();
        model.operation(&mut text, op);
        writeln!(text, "    }}\n    if (prefix == {k}) {{").unwrap();
        model.clone().drain(&mut text);
        writeln!(text, "    }}").unwrap();
        writeln!(released, "  if (prefix == {k}) {{").unwrap();
        for (j, value) in model.cells.iter().enumerate() {
            writeln!(released, "    if (data[{j}] != {value}) return 4;").unwrap();
        }
        writeln!(released, "  }}").unwrap();
        writeln!(main, "  if (run({k}) != 0) return {k};").unwrap();
    }
    format!("{text}  }}\n{released}  return 0;\n}}\n{main}  return 0;\n}}\n")
}

pub fn boundaries() -> [Case; 2] {
    let push = |n| (false, Some(n));
    let pop = (false, None);
    let other = (true, None);
    [
        // Empty retries, full retries, duplicate payload and repeated wraps.
        (
            1,
            1,
            2,
            1,
            vec![
                pop,
                pop,
                push(1),
                push(2),
                push(3),
                pop,
                push(1),
                pop,
                push(4),
                pop,
                pop,
            ],
        ),
        // Adjacent queues on the same allocation, crossing the end twice.
        (
            2,
            1,
            0,
            0,
            vec![
                push(1),
                (true, Some(7)),
                push(2),
                pop,
                push(3),
                pop,
                other,
                push(4),
                (true, Some(-4)),
                pop,
                push(5),
                other,
            ],
        ),
    ]
}

pub const SMALL: [&str; 2] = [
    r#"#include "queue.hpp"
int main() {
  int a[1] = {43};
  int out = 123;
  IntQueue q(a, 1);
  if (q.try_pop(out) || out != 123) return 1;
  return q.size();
}"#,
    r#"#include "queue.hpp"
int main() {
  int a[2] = {43, -1};
  {
    IntQueue p(a, 1);
    IntQueue q(a + 1, 1);
    if (!p.try_push(3)) return 1;
    if (!q.try_push(8)) return 2;
    if (p.size() != 1 || q.size() != 1) return 3;
  }
  if (a[0] != 3 || a[1] != 8) return 4;
  return 0;
}"#,
];

pub fn full(predict_accept: bool) -> String {
    let reject = if predict_accept { "!" } else { "" };
    format!(
        r#"#include "queue.hpp"
int main() {{
  int a[1] = {{43}};
  int out = 123;
  IntQueue q(a, 1);
  if (!q.try_push(3)) return 1;
  if ({reject}q.try_push(8)) return 2;
  if (!q.try_pop(out) || out != 3 || q.size() != 0) return 3;
  return 0;
}}"#
    )
}

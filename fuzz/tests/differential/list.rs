//! Two independently owned lists. Observe every prefix by draining a fresh
//! instance. A final undrained pair exercises destruction on early return.
use super::allocation::{Event, Inventory, Kind};
use ephyra::{Gen, gens};
use std::fmt::Write;

// List selection and operation. No operation requires a nonempty list.
type Op = (bool, u8);
pub type Case = (i16, Vec<Op>);

pub fn cases() -> impl Gen<Value = Case> {
    (
        gens::int(-127..=127),
        gens::vec((gens::bool(), gens::int(0..=4))).len(1..=6),
    )
}

pub fn valid((value, ops): &Case) -> bool {
    (-127..=127).contains(value)
        && (1..=6).contains(&ops.len())
        && ops.iter().all(|(_, op)| *op <= 4)
}

pub fn weight((value, ops): &Case) -> u64 {
    u64::from(value.unsigned_abs())
        + ops
            .iter()
            .map(|(side, op)| 1 + u64::from(*side) + u64::from(*op))
            .sum::<u64>()
}

struct Model<'a> {
    nodes: [Vec<(usize, i16)>; 2],
    out: i16,
    ledger: &'a mut Inventory,
}

impl Model<'_> {
    fn check(&self, text: &mut String) {
        let owned = self
            .nodes
            .iter()
            .flatten()
            .map(|(id, _)| Some(*id))
            .collect::<Vec<_>>();
        self.ledger.check_owners(&owned);
        writeln!(text, "    if (out != {}) return 1;", self.out).unwrap();
        for (side, list) in self.nodes.iter().enumerate() {
            let reject = if list.is_empty() { "!" } else { "" };
            writeln!(text, "    if ({reject}l{side}.empty()) return 2;").unwrap();
        }
    }

    fn pop(&mut self, text: &mut String, side: usize) {
        let list = &mut self.nodes[side];
        let reject = if list.is_empty() {
            ""
        } else {
            let (id, value) = list.remove(0);
            self.ledger.borrow_single(id);
            self.out = value;
            self.ledger.restore(id);
            self.ledger.release(id);
            "!"
        };
        writeln!(
            text,
            "    if ({reject}l{side}.try_pop_front(out)) return 3;"
        )
        .unwrap();
        writeln!(text, "    if (out != {}) return 4;", self.out).unwrap();
    }

    fn clear(&mut self, side: usize) {
        for (id, _) in self.nodes[side].drain(..) {
            self.ledger.release(id);
        }
    }

    fn apply(&mut self, text: &mut String, (right, op): Op, value: i16, sequence: usize) {
        let side = usize::from(right);
        match op {
            0 | 1 => {
                // Equal payloads retain different allocation identities.
                let x = if op == 0 {
                    value
                } else {
                    value + sequence as i16 + 1
                };
                writeln!(text, "    l{side}.push_front({x});").unwrap();
                self.nodes[side].insert(0, (self.ledger.acquire(Kind::Single), x));
            }
            2 => self.pop(text, side),
            3 => {
                writeln!(text, "    l{side}.reverse();").unwrap();
                self.nodes[side].reverse();
            }
            4 => {
                writeln!(text, "    l{side}.clear();").unwrap();
                self.clear(side);
            }
            _ => unreachable!(),
        }
    }
}

pub fn render(case: &Case, early: bool) -> (String, Vec<Event>) {
    assert!(valid(case));
    let (value, ops) = case;
    let mut text = String::from("#include \"int_list.hpp\"\nint main() {\n");
    let mut ledger = Inventory::default();
    for prefix in 1..=ops.len() + usize::from(early) {
        let mut model = Model {
            nodes: Default::default(),
            out: -200,
            ledger: &mut ledger,
        };
        text.push_str("  {\n    IntList l0;\n    IntList l1;\n    int out = -200;\n");
        for (i, &op) in ops.iter().take(prefix).enumerate() {
            model.apply(&mut text, op, *value, i);
        }
        model.check(&mut text);
        if prefix <= ops.len() {
            for side in 0..2 {
                // An empty retry must preserve the last observed value.
                for _ in 0..=model.nodes[side].len() {
                    model.pop(&mut text, side);
                }
            }
        } else {
            text.push_str("    return 0;\n");
            model.clear(1);
            model.clear(0);
        }
        model.ledger.check_owners(&[]);
        text.push_str("  }\n");
    }
    if !early {
        text.push_str("  return 0;\n");
    }
    text.push_str("}\n");
    (text, ledger.complete())
}

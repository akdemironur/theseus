//! A transfer and the eventual disposal of a resource are distinct events.
//! The two owner slots track authority, independent of machine block numbers.
use super::allocation::{Event, Inventory, Kind};
use ephyra::{Gen, gens};
use std::fmt::Write;

// Destination slot and action. A release never leaves an outstanding debt
// between actions, so vector shrinking may remove any subsequence.
type Op = (bool, u8);
pub type Case = (u8, bool, Vec<Op>);

pub fn cases() -> impl Gen<Value = Case> {
    (
        gens::int(0..=240),
        gens::bool(),
        gens::vec((gens::bool(), gens::int(0..=6))).len(1..=6),
    )
}

pub fn valid((initial, _, ops): &Case) -> bool {
    *initial <= 240 && (1..=6).contains(&ops.len()) && ops.iter().all(|(_, op)| *op <= 6)
}

pub fn weight((initial, caught, ops): &Case) -> u64 {
    u64::from(*initial)
        + u64::from(*caught)
        + ops
            .iter()
            .map(|(dst, op)| 1 + u64::from(*dst) + u64::from(*op))
            .sum::<u64>()
}

#[derive(Default)]
struct Model {
    ledger: Inventory,
    // Each allocation stores its own distinct initial value for observation.
    values: Vec<u8>,
    owners: [Option<usize>; 2],
}

impl Model {
    fn fresh(&mut self, value: u8) -> usize {
        let id = self.ledger.acquire(Kind::Single);
        assert_eq!(id, self.values.len());
        self.values.push(value);
        id
    }

    fn replace(&mut self, dst: usize, value: Option<usize>) {
        if let Some(old) = self.owners[dst].take() {
            self.ledger.release(old);
        }
        self.owners[dst] = value;
    }

    fn observe(&mut self, source: &mut String) {
        self.ledger.check_owners(&self.owners);
        for (i, slot) in self.owners.iter().enumerate() {
            writeln!(source, "    {{ int* p = u{i}.get();").unwrap();
            if let Some(id) = *slot {
                self.ledger.borrow_single(id);
                let value = self.values[id];
                writeln!(source, "      if (p == nullptr || *p != {value}) return 1;").unwrap();
                self.ledger.restore(id);
            } else {
                source.push_str("      if (p != nullptr) return 2;\n");
            }
            source.push_str("    }\n");
        }
    }

    fn step(&mut self, text: &mut String, (right, action): Op, value: u8) {
        let dst = usize::from(right);
        let src = 1 - dst;
        let next = match action {
            0..=2 => {
                let statement = match action {
                    0 => format!("u{dst} = static_cast<UniqueInt&&>(u{src});"),
                    1 => format!(
                        "{{ UniqueInt t(u{src}.release()); u{dst} = static_cast<UniqueInt&&>(t); }}"
                    ),
                    _ => format!(
                        "{{ UniqueInt t(static_cast<UniqueInt&&>(u{src})); u{dst} = static_cast<UniqueInt&&>(t); }}"
                    ),
                };
                writeln!(text, "    {statement}").unwrap();
                self.owners[src].take()
            }
            3 => {
                writeln!(text, "    u{dst} = static_cast<UniqueInt&&>(u{dst});").unwrap();
                return; // Explicit contract of this class: no change on self-move.
            }
            4 => {
                writeln!(text, "    u{dst}.reset(new int({value}));").unwrap();
                Some(self.fresh(value))
            }
            5 => {
                writeln!(text, "    u{dst}.reset(nullptr);").unwrap();
                None
            }
            6 => {
                writeln!(text, "    {{ int* raw = u{dst}.release(); delete raw; }}").unwrap();
                None
            }
            _ => unreachable!(),
        };
        self.replace(dst, next);
    }
}

pub fn render(case: &Case) -> (String, Vec<Event>) {
    assert!(valid(case));
    let (initial, caught, ops) = case;
    let mut source = String::from("#include \"unique_int.hpp\"\nint main() {\n");
    source.push_str(if *caught { "  try {\n" } else { "  {\n" });
    writeln!(
        source,
        "    UniqueInt u0;\n    UniqueInt u1(new int({initial}));"
    )
    .unwrap();
    let mut model = Model::default();
    model.owners[1] = Some(model.fresh(*initial));
    model.observe(&mut source);
    for (i, op) in ops.iter().enumerate() {
        model.step(&mut source, *op, initial + 1 + i as u8);
        model.observe(&mut source);
    }
    source.push_str(if *caught {
        "    throw 17;\n  } catch (int e) { return e - 17; }\n}\n"
    } else {
        "    return 0;\n  }\n}\n"
    });
    // Locals leave scope in reverse declaration order on either exit.
    model.replace(1, None);
    model.replace(0, None);
    (source, model.ledger.complete())
}

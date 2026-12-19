//! The oracle assigns identities by allocation order. Block numbers depend
//! on unnamed machine temporaries and cannot be predicted from source text.
use ephyra::{Gen, gens};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Single,
    Array(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Acquire(usize, Kind),
    Release(usize, Kind),
    Boundary(usize),
}

#[derive(Default)]
pub struct Inventory {
    next: usize,
    owned: BTreeMap<usize, Kind>,
    loans: BTreeSet<usize>,
    events: Vec<Event>,
}

impl Inventory {
    pub fn acquire(&mut self, kind: Kind) -> usize {
        let index = self.next;
        self.next += 1;
        assert!(self.owned.insert(index, kind).is_none());
        self.events.push(Event::Acquire(index, kind));
        index
    }

    pub fn borrow(&mut self, id: usize, start: usize, n: usize) {
        let Kind::Array(extent) = self.owned[&id] else {
            panic!("not array storage")
        };
        assert!(start <= extent && n <= extent - start && self.loans.insert(id));
    }

    pub fn borrow_single(&mut self, id: usize) {
        assert_eq!(self.owned[&id], Kind::Single);
        assert!(self.loans.insert(id));
    }

    pub fn check_owners(&self, owners: &[Option<usize>]) {
        assert!(self.loans.is_empty());
        let live = owners.iter().flatten().copied().collect::<Vec<_>>();
        assert_eq!(live.len(), self.owned.len());
        assert_eq!(
            live.into_iter().collect::<BTreeSet<_>>(),
            self.owned.keys().copied().collect()
        );
    }

    pub fn restore(&mut self, id: usize) {
        assert!(self.loans.remove(&id));
    }

    pub fn release(&mut self, id: usize) {
        assert!(!self.loans.contains(&id));
        let kind = self.owned.remove(&id).expect("not owned");
        self.events.push(Event::Release(id, kind));
    }

    pub fn complete(mut self) -> Vec<Event> {
        assert!(self.owned.is_empty() && self.loans.is_empty());
        self.events.push(Event::Boundary(0));
        self.events
    }
}

pub fn parse(stderr: &str) -> Option<Vec<Event>> {
    let mut events = Vec::new();
    let mut seen = BTreeSet::new();
    let mut live = BTreeMap::new();
    let mut done = false;
    for line in stderr.lines() {
        if done {
            return None;
        }
        match line.split_whitespace().collect::<Vec<_>>().as_slice() {
            ["allocation", "boundary", count] => {
                let n = count.parse().ok()?;
                if n != live.len() {
                    return None;
                }
                events.push(Event::Boundary(n));
                done = true;
            }
            ["allocation", action, id, kind, n] => {
                let block: usize = id.parse().ok()?;
                if block == 0 {
                    return None;
                }
                let allocation = match (*kind, n.parse::<usize>().ok()?) {
                    ("single", 1) => Kind::Single,
                    ("array", extent) => Kind::Array(extent),
                    _ => return None,
                };
                match *action {
                    "acquire" => {
                        let index = seen.len();
                        if !seen.insert(block) {
                            return None;
                        }
                        live.insert(block, (index, allocation));
                        events.push(Event::Acquire(index, allocation));
                    }
                    "release" => {
                        let (index, initial) = live.remove(&block)?;
                        if allocation != initial {
                            return None;
                        }
                        events.push(Event::Release(index, allocation));
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
    done.then_some(events)
}

// (prefix length, values to reverse, suffix length, release permutation, second call).
pub type Case = (u8, Vec<i32>, u8, u8, bool);

pub fn cases() -> impl Gen<Value = Case> {
    (
        gens::int(0..=2),
        gens::vec(gens::int(-127..=127)).len(0..=5),
        gens::int(0..=2),
        gens::int(0..=5),
        gens::bool(),
    )
}

pub fn valid((left, xs, right, order, _): &Case) -> bool {
    *left <= 2
        && *right <= 2
        && *order <= 5
        && xs.len() <= 5
        && xs.iter().all(|x| (-127..=127).contains(x))
}

pub fn weight((left, xs, right, order, twice): &Case) -> u64 {
    u64::from(left + right + order)
        + u64::from(*twice)
        + xs.iter()
            .map(|x| 1 + u64::from(x.unsigned_abs()))
            .sum::<u64>()
}

pub fn dynamic(case: &Case) -> (String, Vec<Event>) {
    assert!(valid(case));
    let (left, xs, right, order, twice) = case;
    let definition = include_str!("../../../examples/library/reverse.cpp")
        .split_once("int main()")
        .unwrap()
        .0;
    let mut cells = vec![-200; usize::from(*left)];
    cells.extend(xs);
    cells.extend(vec![200; usize::from(*right)]);
    let values = cells
        .iter()
        .map(i32::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let mut source = format!(
        "{definition}int main() {{\n  int* a = new int[{}]{{{values}}};\n",
        cells.len()
    );
    source.push_str("  int* frame = new int(42);\n  int* spare = new int[0];\n  int error = 0;\n");
    let mut ledger = Inventory::default();
    let base = ledger.acquire(Kind::Array(cells.len()));
    let frame = ledger.acquire(Kind::Single);
    let spare = ledger.acquire(Kind::Array(0));
    let releases = [
        [base, frame, spare],
        [base, spare, frame],
        [frame, base, spare],
        [frame, spare, base],
        [spare, base, frame],
        [spare, frame, base],
    ];
    source.push_str("  {\n");
    writeln!(source, "    int* view = a + {left};").unwrap();
    let off = usize::from(*left);
    ledger.borrow(base, off, xs.len());
    for _ in 0..=usize::from(*twice) {
        writeln!(source, "    reverse(view, {});", xs.len()).unwrap();
        cells[off..off + xs.len()].reverse();
        for (i, value) in cells.iter().enumerate() {
            writeln!(source, "    if (a[{i}] != {value}) error = 1;").unwrap();
        }
        source.push_str("    if (*frame != 42) error = 2;\n");
    }
    source.push_str("  }\n  int* empty = nullptr;\n  delete empty;\n  delete[] empty;\n");
    ledger.restore(base);
    for id in releases[usize::from(*order)] {
        ledger.release(id);
        let line = ["delete[] a;", "delete frame;", "delete[] spare;"][id];
        writeln!(source, "  {line}").unwrap();
    }
    source.push_str("  return error;\n}\n");
    (source, ledger.complete())
}

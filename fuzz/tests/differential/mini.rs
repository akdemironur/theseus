//! Independent value and allocation histories for MiniVector. Failures
//! are selected relative to the next operation so every shrink remains
//! executable and a retry observes the surviving vector.
use super::allocation::{Event, Inventory, Kind};
use ephyra::{Gen, gens};
use std::fmt::Write;

// Initial full capacity, payload seed and a list of (operation, fault).
// Faults 1..=3 select first, middle or last copy. Faults 4..=6 do the
// same for allocations, including the pointer table. For operation 9
// the second coordinate selects a guard, with both credits observable.
pub type Case = (u8, i16, Vec<(u8, u8)>);

pub fn cases() -> impl Gen<Value = Case> {
    (
        gens::int(0..=3),
        gens::int(-127..=127),
        gens::vec((gens::int(0..=9), gens::int(0..=6))).len(1..=5),
    )
}

pub fn valid((n, x, ops): &Case) -> bool {
    *n <= 3
        && (-127..=127).contains(x)
        && (1..=5).contains(&ops.len())
        && ops.iter().all(|(op, fault)| *op <= 9 && *fault <= 6)
}

pub fn weight((n, x, ops): &Case) -> u64 {
    u64::from(*n)
        + u64::from(x.unsigned_abs())
        + ops
            .iter()
            .map(|(op, fault)| 1 + u64::from(*op) + u64::from(*fault))
            .sum::<u64>()
}

#[derive(Default)]
struct Vector {
    table: Option<usize>,
    capacity: usize,
    items: Vec<(usize, i16)>,
}

impl Vector {
    fn drop_last(&mut self, ledger: &mut Inventory, destroyed: &mut usize) {
        ledger.release(self.items.pop().unwrap().0);
        *destroyed += 1;
    }

    fn clear(&mut self, ledger: &mut Inventory, destroyed: &mut usize) {
        while !self.items.is_empty() {
            self.drop_last(ledger, destroyed);
        }
    }

    fn dispose(mut self, ledger: &mut Inventory, destroyed: &mut usize) {
        self.clear(ledger, destroyed);
        if let Some(table) = self.table {
            ledger.release(table);
        }
    }
}

#[derive(Default)]
struct Oracle {
    vector: Vector,
    ledger: Inventory,
    destroyed: usize,
    text: String,
}

impl Oracle {
    fn check(&mut self) {
        let v = &self.vector;
        assert!(v.items.len() <= v.capacity);
        assert_eq!(v.table.is_none(), v.capacity == 0);
        let mut owners = vec![v.table];
        owners.extend(v.items.iter().map(|&(id, _)| Some(id)));
        self.ledger.check_owners(&owners);
        writeln!(
            self.text,
            "    if (v.size() != {} || v.capacity() != {} || p.destroyed != {}) return 1;",
            v.items.len(),
            v.capacity,
            self.destroyed
        )
        .unwrap();
        for (i, &(_, value)) in v.items.iter().enumerate() {
            writeln!(self.text, "    if (v.at({i}).value != {value}) return 2;").unwrap();
        }
    }

    // A copy can throw inside construction. A failed object never
    // becomes live, so the ledger counts only earlier successful objects.
    fn insert(&mut self, op: u8, value: i16, fault: u8) {
        let old = &self.vector;
        let n = old.items.len();
        let push = op < 2;
        let alias = op == 1 && n > 0;
        let moving = op == 4;
        let cap = match op {
            0 | 1 if n == old.capacity => (2 * n).max(1),
            3 | 4 => old.capacity + 1,
            _ => old.capacity,
        };
        let grow = cap > old.capacity;
        let count = if grow { n } else { 0 } + usize::from(push);
        let slots = usize::from(grow);
        let calls = count + slots;
        let fail = |len: usize| match fault {
            1 | 4 => 0,
            2 | 5 => len / 2,
            _ => len.saturating_sub(1),
        };
        let copy = (1..=3).contains(&fault).then(|| fail(count));
        let alloc = (fault >= 4).then(|| fail(calls));
        let failed_alloc = alloc.is_some_and(|at| at < calls);
        let failed_copy = !moving && copy.is_some_and(|at| at < count);
        let result = if failed_alloc {
            71
        } else if failed_copy {
            72
        } else {
            0
        };
        let prefix = if failed_alloc {
            alloc.unwrap().saturating_sub(slots)
        } else if failed_copy {
            copy.unwrap()
        } else {
            count
        };

        let mut values = Vec::new();
        if grow {
            values.extend(old.items.iter().map(|&(_, x)| x));
        }
        if push {
            values.push(if alias { old.items[0].1 } else { value });
        }
        let borrow = old
            .items
            .first()
            .copied()
            .filter(|_| !grow || result != 0 || alias);
        let preserve = borrow.is_some() && (!grow || result != 0);
        if let Some((id, _)) = borrow {
            self.ledger.borrow_single(id);
        }
        let mut built = Vector {
            capacity: cap,
            ..Vector::default()
        };
        if grow && alloc != Some(0) {
            built.table = Some(self.ledger.acquire(Kind::Array(cap)));
        }
        for x in values.into_iter().take(prefix) {
            built.items.push((self.ledger.acquire(Kind::Single), x));
        }
        if let Some((id, _)) = borrow {
            self.ledger.restore(id);
        }
        if result != 0 {
            built.dispose(&mut self.ledger, &mut self.destroyed);
        } else if grow {
            std::mem::replace(&mut self.vector, built)
                .dispose(&mut self.ledger, &mut self.destroyed);
        } else {
            self.vector.items.extend(built.items);
        }

        let call = if alias {
            "v.push_back(v.at(0))".to_string()
        } else if push {
            "v.push_back(x)".to_string()
        } else if moving {
            format!("v.reserve_move({cap})")
        } else {
            format!("v.reserve({cap})")
        };
        self.text.push_str("    {\n");
        if preserve {
            self.text
                .push_str("      const Tracked* keep = &v.at(0);\n");
        }
        writeln!(
            self.text,
            "      x.value = {value}; p.copies = {}; p.allocations = {};",
            copy.map_or(-1, |n| n as i32),
            alloc.map_or(-1, |n| n as i32)
        )
        .unwrap();
        if fault != 0 {
            writeln!(self.text, "      int status = 0;").unwrap();
            writeln!(
                self.text,
                "      try {{ {call}; }} catch (int code) {{ status = code; }}"
            )
            .unwrap();
            writeln!(self.text, "      if (status != {result}) return 3;").unwrap();
            let unused = if moving { copy.unwrap_or(0) } else { 0 };
            let left = if copy.is_some() { unused as i32 } else { -1 };
            let credits = if alloc.is_some() { 0 } else { -1 };
            writeln!(
                self.text,
                "      if (p.copies != {left} || p.allocations != {credits}) return 8;"
            )
            .unwrap();
        } else {
            writeln!(self.text, "      {call};").unwrap();
        }
        self.text
            .push_str("      p.copies = -1; p.allocations = -1;\n");
        if preserve {
            self.text
                .push_str("      if (&v.at(0) != keep) return 4;\n");
        }
        self.text.push_str("    }\n");
        self.check();
        if result != 0 {
            self.insert(op, value, 0);
        }
    }

    fn guard(&mut self, selector: u8) {
        let (call, expected) = match selector {
            0 => ("v.push_back(other)", 74),
            1 => ("v.reserve(1048577)", 73),
            2 => ("v.reserve_move(1048577)", 73),
            3 => ("v.reserve(-1)", 0),
            4 => ("v.reserve_move(-1)", 0),
            5 => ("v.reserve(2147483647)", 73),
            6 => ("v.reserve_move(2147483647)", 73),
            _ => unreachable!(),
        };
        self.text.push_str("    {\n");
        if let Some(&(id, _)) = self.vector.items.first() {
            self.ledger.borrow_single(id);
            self.text
                .push_str("      const Tracked* keep = &v.at(0);\n");
        }
        if selector == 0 {
            self.text
                .push_str("      GrowthPlan q; Tracked other(17,q);\n");
        }
        writeln!(
            self.text,
            "      p.allocations = 0; p.copies = 1;
      int status = 0;
      try {{ {call}; }} catch (int code) {{ status = code; }}
      if (status != {expected} || p.allocations != 0 || p.copies != 1) return 9;
      p.allocations = -1; p.copies = -1;"
        )
        .unwrap();
        if selector == 0 {
            self.text.push_str(
                "      if (other.value != 17 || q.allocations != -1 || q.copies != -1 || q.destroyed != 0) return 10;\n",
            );
        }
        if let Some(&(id, _)) = self.vector.items.first() {
            self.ledger.restore(id);
            self.text
                .push_str("      if (&v.at(0) != keep) return 4;\n");
        }
        self.text.push_str("    }\n");
    }

    fn apply(&mut self, op: u8, x: i16, fault: u8) {
        match op {
            0..=4 => return self.insert(op, x, fault),
            5 => {
                self.vector.clear(&mut self.ledger, &mut self.destroyed);
                self.text.push_str("    v.clear();\n");
            }
            6 => {
                if !self.vector.items.is_empty() {
                    self.vector.drop_last(&mut self.ledger, &mut self.destroyed);
                }
                self.text.push_str("    if (v.size() > 0) v.pop_back();\n");
            }
            7 => {
                // Move into a temporary, reuse the source and assign back
                // over one owned object. The transferred table survives.
                let table = self.ledger.acquire(Kind::Array(1));
                let item = self.ledger.acquire(Kind::Single);
                self.ledger.release(item);
                self.ledger.release(table);
                self.destroyed += 1;
                self.text.push_str(
                    "    {
      MiniVector tmp(static_cast<MiniVector&&>(v));
      if (v.size() != 0 || v.capacity() != 0) return 5;
      v.push_back(x);
      v = static_cast<MiniVector&&>(tmp);
      if (tmp.size() != 0 || tmp.capacity() != 0) return 6;
    }
",
                );
            }
            8 => self
                .text
                .push_str("    v = static_cast<MiniVector&&>(v);\n"),
            9 => self.guard(fault),
            _ => unreachable!(),
        }
        self.check();
    }
}

pub fn render((n, x, ops): &Case) -> (String, Vec<Event>) {
    let mut model = Oracle::default();
    model.text.push_str(
        "#include \"mini_vector.hpp\"
int main() {
  GrowthPlan p;
  Tracked x(0,p);
  {
    MiniVector v(p);
",
    );
    if *n > 0 {
        let count = usize::from(*n);
        model.vector.table = Some(model.ledger.acquire(Kind::Array(count)));
        model.vector.capacity = count;
        writeln!(model.text, "    v.reserve({n});").unwrap();
        for i in 0..*n {
            model.insert(0, *x + i16::from(i), 0);
        }
    }
    for (i, &(op, fault)) in ops.iter().enumerate() {
        model.apply(op, *x - 1 - i as i16, fault);
    }
    model
        .vector
        .dispose(&mut model.ledger, &mut model.destroyed);
    writeln!(
        model.text,
        "  }}\n  if (p.destroyed != {}) return 7;\n  return 0;\n}}",
        model.destroyed
    )
    .unwrap();
    (model.text, model.ledger.complete())
}

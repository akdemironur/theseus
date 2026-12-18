// The fixture supplies the expected history independently of the C++
// constructors and destructors. Both native and Lean executions compare
// every field before the following event can change the cursor.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Enter = 0,
    Complete = 1,
    Fail = 2,
    Destroy = 3,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Event {
    pub kind: Kind,
    pub slot: u8,
    pub generation: u8,
}

pub fn checker(expected: &[Event]) -> String {
    let n = i32::try_from(expected.len()).expect("trace length fits the C++ cursor");
    let capacity = n.max(1); // C++20 has no zero-length member arrays.
    let column = |field: fn(&Event) -> u8| {
        expected
            .iter()
            .map(|event| field(event).to_string())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let kinds = column(|e| e.kind as u8);
    let slots = column(|e| e.slot);
    let generations = column(|e| e.generation);
    // Starting from 0, used advances only while below n. No suffix can
    // wrap the cursor, clear an earlier error or access a past-end entry.
    format!(
        "struct Trace {{
  int kinds[{capacity}]{{{kinds}}};
  int slots[{capacity}]{{{slots}}};
  int generations[{capacity}]{{{generations}}};
  int used = 0;
  int mismatch = 0;
  int overflow = 0;
  void push(int kind, int slot, int generation) {{
    if (used >= {n}) {{ overflow = 1; return; }}
    if (kind != kinds[used] || slot != slots[used] || generation != generations[used])
      mismatch = 1;
    ++used;
  }}
  int accepted() {{ return !mismatch && !overflow && used == {n}; }}
}};"
    )
}

// Inject data into the same checker used by the lifetime programs. No
// mutation performs a second destructor call or touches an expired object.
pub fn mutations() -> Vec<(String, bool)> {
    use Kind::*;
    use std::fmt::Write;

    let mut cases = Vec::new();
    let mut case = |name: &str, expected: &[Event], actual: &[Event], accept: bool| {
        assert_eq!(actual == expected, accept, "{name}");
        let mut source = format!(
            "// {name}\n{}\nint main() {{\n  Trace trace{{}};\n",
            checker(expected)
        );
        for e in actual {
            writeln!(
                source,
                "  trace.push({}, {}, {});",
                e.kind as u8, e.slot, e.generation
            )
            .unwrap();
        }
        source.push_str("  return trace.accepted();\n}\n");
        cases.push((source, accept));
    };
    let first = |kind, slot| Event {
        kind,
        slot,
        generation: 1,
    };
    let normal = [
        first(Enter, 1),
        first(Complete, 1),
        first(Enter, 2),
        first(Complete, 2),
        first(Enter, 3),
        first(Complete, 3),
        first(Enter, 4),
        first(Complete, 4),
        first(Destroy, 4),
        first(Destroy, 3),
        first(Destroy, 2),
        first(Destroy, 1),
    ];
    let short = &normal[..normal.len() - 1];
    let mut long = normal.to_vec();
    long.push(first(Destroy, 1));
    // Document the old collision separately from the exact oracle. Entry
    // and destruction alone give 12344321, 1234432 and 123443211.
    for word in [&normal[..], short, &long] {
        let old = word
            .iter()
            .filter(|e| e.kind != Complete)
            .fold(34u32, |n, e| 5 * n + u32::from(e.slot));
        assert_eq!(old % 251, 188);
    }
    case("complete array", &normal, &normal, true);
    case("missing last destruction", &normal, short, false);
    case("duplicate last destruction", &normal, &long, false);
    long.extend([first(Enter, 5), first(Fail, 5)]);
    case("additional events after saturation", &normal, &long, false);
    let mut swapped = normal;
    swapped.swap(8, 9);
    case("wrong destruction order", &normal, &swapped, false);
    let mut duplicate = normal;
    duplicate[9] = duplicate[8];
    case("duplicate at unchanged length", &normal, &duplicate, false);
    let mut wrong_kind = normal;
    wrong_kind[1].kind = Fail;
    case(
        "failure in place of completion",
        &normal,
        &wrong_kind,
        false,
    );

    let failure = [
        first(Enter, 1),
        first(Complete, 1),
        first(Enter, 2),
        first(Fail, 2),
        first(Destroy, 1),
    ];
    case("completed prefix rollback", &failure, &failure, true);
    let mut incomplete = failure;
    incomplete[4] = first(Destroy, 2);
    case("destroying a failed element", &failure, &incomplete, false);

    let next = |kind| Event {
        kind,
        slot: 7,
        generation: 2,
    };
    let reuse = [
        first(Enter, 7),
        first(Complete, 7),
        first(Destroy, 7),
        next(Enter),
        next(Complete),
        next(Destroy),
    ];
    case("reuse of one slot", &reuse, &reuse, true);
    let mut stale = reuse;
    stale[5].generation = 1;
    case("obsolete lifetime at the same slot", &reuse, &stale, false);
    case("empty history", &[], &[], true);
    case("zero capacity overflow", &[], &reuse, false);
    cases
}

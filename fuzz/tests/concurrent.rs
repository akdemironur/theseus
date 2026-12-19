//! Opt-in finite FIFO histories. This target is separate from sequential
//! Step rule counts and comparison of byte-valued exit codes.
use ephyra::{Config, Gen, check, check_generator, check_shrinker, gens};
use std::collections::BTreeSet;

#[path = "../native.rs"]
#[allow(dead_code)]
mod drivers;
#[path = "concurrent/machine.rs"]
mod machine;
#[path = "concurrent/model.rs"]
mod model;
#[path = "concurrent/native.rs"]
mod native;
#[path = "concurrent/oracle.rs"]
mod oracle;

type Case = (u8, Vec<u8>, Vec<u8>, Vec<bool>);

#[ephyra::generator]
fn valid(case: &Case) -> bool {
    let (cap, l, r, schedule) = case;
    (1..=3).contains(cap)
        && [l, r]
            .into_iter()
            .all(|s| (1..=3).contains(&s.len()) && s.iter().all(|arg| *arg <= 3))
        && schedule.len() <= 22
}

#[ephyra::generator(valid)]
fn inputs() -> impl Gen<Value = Case> {
    let script = || gens::vec(gens::int(0..=3)).len(1..=3);
    (
        gens::int(1..=3),
        script(),
        script(),
        gens::vec(gens::bool()).len(0..=22),
    )
}

fn weight((cap, l, r, schedule): &Case) -> u64 {
    u64::from(*cap)
        + l.iter()
            .chain(r)
            .map(|arg| 1 + u64::from(*arg))
            .sum::<u64>()
        + schedule.iter().map(|b| 1 + u64::from(*b)).sum::<u64>()
}

fn config(name: &str, tests: u64) -> Config {
    Config::default()
        .name(name)
        .tests(tests)
        .seed(20270123)
        .timeout(std::time::Duration::from_secs(180))
        .failures(8)
}

#[test]
fn fifo_generator() {
    check_generator(&config("fifo_generator", 4096), inputs(), valid).assert_passed();
    check_shrinker(&config("fifo_shrinker", 4096), inputs(), valid, weight).assert_passed();
    let sample = |seed| ephyra::Source::new(seed, 32).draw(&inputs());
    let mut sources = BTreeSet::new();
    let mut schedules = BTreeSet::new();
    for seed in 0..256 {
        let case = sample(seed);
        assert_eq!(case, sample(seed));
        sources.insert(native::source(&case));
        let choices = model::choices(&case);
        let log = model::simulate(&case, &choices);
        assert_eq!(log[..2], [oracle::Event::Call(0), oracle::Event::Call(1)]);
        schedules.insert(choices);
    }
    assert!(sources.len() > 128 && schedules.len() > 80);
}

#[test]
fn fifo_histories() {
    let machine = machine::Machine::new();
    let gcc = std::env::var("CXX").unwrap_or_else(|_| "g++".into());
    let clang = drivers::clang();
    for compiler in [&gcc, &clang] {
        let version = drivers::invoke(std::process::Command::new(compiler).arg("--version"));
        assert!(version.status.success());
        eprintln!(
            "{compiler}: {}",
            String::from_utf8_lossy(&version.stdout)
                .lines()
                .next()
                .unwrap()
        );
    }
    let mut sources = BTreeSet::new();
    let mut histories = BTreeSet::new();
    let mut prefixes = 0;
    let mut compare = |case: Case| {
        assert!(valid(&case));
        let choices = model::choices(&case);
        let log = model::simulate(&case, &choices);
        machine.scheduled(&case, &choices, &log);
        histories.insert(log);
        prefixes += choices.len();
        sources.insert(native::compare(&case, &gcc, &clang));
    };
    compare((1, vec![0], vec![0], vec![]));
    compare((1, vec![1, 2], vec![0, 0], vec![]));
    compare((2, vec![1, 1, 0], vec![1, 0, 0], vec![true; 22]));
    compare((
        3,
        vec![2, 3, 0],
        vec![0, 1, 0],
        vec![false, true, true, false],
    ));
    let report = check(&config("fifo_histories", 8), inputs(), compare);
    eprintln!("{report}");
    eprintln!(
        "Concurrent FIFO: {} sources, {} histories, {prefixes} scheduled prefixes",
        sources.len(),
        histories.len()
    );
    report.assert_passed();
}

#[test]
fn fifo_exhaustive() {
    let machine = machine::Machine::new();
    let (mut full_count, mut prefix_count) = (0, 0);
    for cap in 1..=3 {
        for left in 0..=3 {
            for right in 0..=3 {
                let case = (cap, vec![left], vec![right], vec![]);
                let (full, prefixes) = oracle::small(&case);
                let mut actual = BTreeSet::new();
                let mut seen = BTreeSet::new();
                for mask in 0..256usize {
                    let picks: Vec<_> = (0..8).map(|i| (mask >> i) & 1).collect();
                    let log = model::simulate(&case, &picks);
                    for k in 0..log.len() {
                        seen.insert(log[..k].to_vec());
                    }
                    actual.insert(log);
                }
                assert_eq!(actual, full, "complete {case:?}");
                assert_eq!(seen, prefixes, "prefixes {case:?}");
                machine.all(&case, &full);
                full_count += full.len();
                prefix_count += prefixes.len();
            }
        }
    }
    eprintln!(
        "FIFO exhaustive 48 cases, 12288 schedules, {full_count} histories and {prefix_count} prefixes"
    );
}

#[test]
fn fifo_controls() {
    let accepts = |case: &Case, log: &str, complete| {
        oracle::accepts(case, &oracle::parse(log).unwrap(), complete, None)
    };
    let one = (1, vec![1], vec![0], vec![]);
    assert!(accepts(&one, "c1 c0 r1:1:1 r0:1:123 s:0", true));
    assert!(accepts(&one, "c1 c0 r1:1:1", false)); // complete pending push
    assert!(accepts(&one, "c1 c0 r1:0:123", false)); // discard pending push
    assert!(!accepts(&one, "c1 c0 r1:1:2", false));
    assert!(!accepts(&one, "c1 r1:1:1 c0 r0:1:123 s:0", true)); // real time
    assert!(!accepts(&one, "c1 r1:0:0 c0 r0:1:123 s:1", true)); // empty out
    assert!(!accepts(&one, "c1 r1:0:123 c0 r0:1:123 s:0", true)); // lost item
    assert!(!accepts(&one, "c0 c0 r0:1:123", false));
    assert!(!accepts(&one, "c0 c1 r0:1:123 s:1", true));
    assert!(!accepts(&one, "c0 c1 r0:1:123 r1:1:1", true));
    let fifo = (2, vec![1, 2], vec![0, 0], vec![]);
    assert!(accepts(
        &fifo,
        "c0 r0:1:123 c0 r0:1:123 c1 r1:1:1 c1 r1:1:2 s:0",
        true
    ));
    assert!(!accepts(
        &fifo,
        "c0 r0:1:123 c0 r0:1:123 c1 r1:1:2 c1 r1:1:1 s:0",
        true
    ));
    for bad in [
        "", " c0", "c2", "c0 c1 ", "r1:2:0", "r0:1:00", "s:+1", "s:256",
    ] {
        assert!(oracle::parse(bad).is_none(), "{bad}");
    }
}

// Synthetic invalid postcondition "the first invocation wins". Keep
// exactly the relevant overlap and rejection while shrinking.
#[test]
fn fifo_overlap_reduction() {
    use oracle::Event::*;
    let witness = |case: &Case| {
        if case.0 != 1 || case.1[0] == 0 || case.2[0] == 0 {
            return false;
        }
        let log = model::simulate(case, &model::choices(case));
        log.starts_with(&[Call(0), Call(1), Ret(1, true, 123), Ret(0, false, 123)])
    };
    let original = (
        1,
        vec![3, 2, 1],
        vec![2, 1, 3],
        vec![true, true, true, false, false, false, true, true],
    );
    assert!(witness(&original));
    let mut minimum = original.clone();
    while let Some(smaller) = inputs()
        .shrink_candidates(&minimum)
        .into_iter()
        .find(witness)
    {
        assert!(valid(&smaller) && weight(&smaller) < weight(&minimum));
        minimum = smaller;
    }
    assert_eq!((minimum.1.len(), minimum.2.len()), (1, 1));
    assert!(witness(&minimum));
    eprintln!("FIFO overlap synthetic control {original:?} -> {minimum:?}");
}

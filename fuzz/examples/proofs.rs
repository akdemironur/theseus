//! Manual input stream for proof_campaign.py. Keep it out of the serial tests.
#[path = "../native.rs"]
mod drivers;
use ephyra::{BoxGen, Config, Gen, GenExt, check, check_generator, check_shrinker, gens};
use std::{env, path::Path};

// (statement shape, initial value or threshold, increment or count).
type Case = (u8, u8, u8);

fn inputs(family: &str) -> BoxGen<Case> {
    match family {
        "reference" | "branch" | "framed" => {
            BoxGen::new((gens::int(0..=3), gens::int(2..=20), gens::int(1..=7)))
        }
        "loop" => BoxGen::new((gens::int(0..=1), gens::int(0..=249), gens::int(0..=3))),
        "ring" => BoxGen::new((gens::int(0..=7), gens::int(0..=240), gens::int(1..=4))),
        "queue" => BoxGen::new((gens::int(0..=191), gens::int(0..=240), gens::int(1..=4))),
        // Two scripts, each an index among 4 + 16 + 64 nonempty words.
        "fifo" => BoxGen::new((gens::int(0..=83), gens::int(0..=83), gens::int(1..=3))),
        "search" => BoxGen::new((gens::int(0..=7), gens::int(0..=255), gens::int(0..=124))),
        // MiniVector shapes select failure prefixes, aliases and growth histories.
        "mini" | "history" => {
            BoxGen::new((gens::int(0..=255), gens::int(0..=63), gens::int(0..=63)))
        }
        // Shape fixes the type, extent, swaps, read index and interior aliases.
        "refarray" => BoxGen::new((gens::int(0..=255), gens::int(0..=240), gens::int(0..=240))),
        "list" => BoxGen::new((gens::int(0..=3), gens::int(0..=230), gens::int(0..=8))),
        "unique" => BoxGen::new((gens::int(0..=5), gens::int(0..=240), gens::int(0..=7))),
        "dynamic" => BoxGen::new((gens::int(0..=11), gens::int(0..=240), gens::int(0..=5))),
        "reverse" => BoxGen::new((gens::int(0..=9), gens::int(0..=240), gens::int(0..=4))),
        "guard" => BoxGen::new((
            gens::int(0..=0),
            gens::int(1..=126).filter("omit fixture", |&n| n != 40),
            gens::int(0..=0),
        )),
        _ => panic!("unknown proof property {family}"),
    }
}

fn domain(family: &str, &(s, n, k): &Case) -> bool {
    match family {
        "loop" => s < 2 && n <= 249 && k <= 3 && n.checked_add(2 * k).is_some(),
        "ring" => s < 8 && n <= 240 && (1..=4).contains(&k),
        "queue" => s < 192 && n <= 240 && (1..=4).contains(&k),
        "fifo" => s < 84 && n < 84 && (1..=3).contains(&k),
        "search" => s < 8 && k < 125,
        "mini" | "history" => n <= 63 && k <= 63,
        "refarray" => n <= 240 && k <= 240,
        "list" => s < 4 && n <= 230 && k <= 8,
        "unique" => s < 6 && n <= 240 && k <= 7,
        "dynamic" => s < 12 && n <= 240 && k <= 5,
        "reverse" => s < 10 && n <= 240 && k <= 4,
        "guard" => s == 0 && (1..=126).contains(&n) && n != 40 && k == 0,
        _ => s < 4 && (2..=20).contains(&n) && (1..=7).contains(&k),
    }
}

fn emit((s, n, k): Case) {
    println!("{s} {n} {k}");
}

fn main() {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let family = &args[1];
    if args[0] == "native" {
        let gcc = env::var("CXX").unwrap_or_else(|_| "g++".into());
        let tmp = tempfile::tempdir().unwrap();
        let flags = args[2..].iter().map(String::as_str).collect::<Vec<_>>();
        for compiler in [gcc, drivers::clang()] {
            for opt in ["-O0", "-O2"] {
                let value = drivers::native(
                    &compiler,
                    opt,
                    &flags,
                    Path::new(family),
                    tmp.path().join("sample"),
                )
                .unwrap_or_else(|e| panic!("{compiler} {opt}: {e}"));
                println!("{value}");
            }
        }
        return;
    }
    let cfg = Config::default()
        .name(family)
        .seed(20261218)
        .no_regressions();
    let valid = |c: &Case| domain(family, c);
    match args[0].as_str() {
        "check" => {
            let cfg = cfg.tests(4096);
            check_generator(&cfg, inputs(family), valid).assert_passed();
            check_shrinker(&cfg, inputs(family), valid, |&(s, n, k)| {
                u64::from(s) + u64::from(n) + u64::from(k)
            })
            .assert_passed();
        }
        "draw" => {
            let report = check(&cfg.tests(6), inputs(family), |c| {
                assert!(valid(&c));
                emit(c);
            });
            report.assert_passed();
        }
        "shrink" => {
            let p = |i: usize| args[i].parse::<u8>().unwrap();
            let original = (p(2), p(3), p(4));
            assert!(valid(&original));
            if family == "fifo" && (original.0 >= 4 || original.1 >= 4) {
                // Try the two overlapping invocations without their suffixes.
                emit((original.0 % 4, original.1 % 4, original.2));
            }
            for c in inputs(family).shrink_candidates(&original) {
                assert!(valid(&c));
                // FIFO candidates may shorten either worker. The two
                // initial invocations must keep their operation kinds.
                let same_shape = if family == "fifo" {
                    (c.0 % 4 == 0) == (original.0 % 4 == 0)
                        && (c.1 % 4 == 0) == (original.1 % 4 == 0)
                } else {
                    c.0 == original.0
                };
                if same_shape
                    && match family.as_str() {
                        "branch" => c.2 % 3 == original.2 % 3,
                        "loop" | "reverse" | "dynamic" => c.2.min(2) == original.2.min(2),
                        _ => true,
                    }
                {
                    emit(c);
                }
            }
        }
        _ => panic!("use draw, check, shrink or native"),
    }
}

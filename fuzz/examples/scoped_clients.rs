//! Source grammar for scoped_clients.py. Zero is an outer guard and
//! 1..=3 are independent inner guard lifetimes, not a zero-work script.
use ephyra::{Config, Gen, check, check_generator, check_shrinker, gens};

// Body, left worker shape, right worker shape, initial state and source layout.
type Case = (u8, u8, u8, u8, u8);

fn cases() -> impl Gen<Value = Case> {
    (
        gens::int(0..=3),
        gens::int(0..=3),
        gens::int(0..=3),
        gens::int(0..=9),
        gens::int(0..=31),
    )
}

fn valid(&(body, left, right, initial, style): &Case) -> bool {
    body < 4 && left < 4 && right < 4 && initial < 10 && style < 32
}

fn size(&(a, b, c, d, e): &Case) -> u64 {
    [a, b, c, d, e].into_iter().map(u64::from).sum()
}

fn emit((a, b, c, d, e): Case) {
    println!("{a} {b} {c} {d} {e}");
}

fn main() {
    let cfg = Config::default()
        .name("scoped_clients")
        .seed(470127)
        .no_regressions();
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("draw") => {
            check(&cfg.tests(4), cases(), |c| {
                assert!(valid(&c));
                emit(c);
            })
            .assert_passed();
        }
        Some("check") => {
            let cfg = cfg.tests(4096);
            check_generator(&cfg, cases(), valid).assert_passed();
            check_shrinker(&cfg, cases(), valid, size).assert_passed();
        }
        Some("shrink") => {
            let mut p = || args.next().unwrap().parse::<u8>().unwrap();
            let c = (p(), p(), p(), p(), p());
            assert!(valid(&c));
            for d in cases().shrink_candidates(&c) {
                assert!(valid(&d) && size(&d) < size(&c));
                // Keep both scripts and their complete projected histories.
                if c.0 == d.0 && c.1 == d.1 && c.2 == d.2 && c.3 == d.3 {
                    emit(d);
                }
            }
        }
        _ => panic!("expected draw, check or shrink"),
    }
}

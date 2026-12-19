//! Opt-in Ephyra stream consumed by argument_orders.py.
use ephyra::{Config, Gen, check, check_generator, check_shrinker, gens};

// Operands, callee expression, observation, name/position, initial value.
type Case = (u8, u8, u8, u8, u8);

fn cases() -> impl Gen<Value = Case> {
    (
        gens::int(0..=2),
        gens::int(0..=1),
        gens::int(0..=1),
        gens::int(0..=31),
        gens::int(0..=7),
    )
}

fn valid(&(operands, expression, observation, style, n): &Case) -> bool {
    operands < 3 && expression < 2 && observation < 2 && style <= 31 && n <= 7
}

fn size(&(a, b, c, d, e): &Case) -> u64 {
    [a, b, c, d, e].into_iter().map(u64::from).sum()
}

fn emit((a, b, c, d, e): Case) {
    println!("{a} {b} {c} {d} {e}");
}

fn main() {
    let cfg = Config::default()
        .name("argument_orders")
        .seed(427007)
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
                if (c.0, c.1, c.2) == (d.0, d.1, d.2) {
                    emit(d);
                }
            }
        }
        _ => panic!("expected draw, check or shrink"),
    }
}

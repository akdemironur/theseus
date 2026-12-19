//! Opt-in typed streams for the second independent application round.
use ephyra::{Config, Gen, check, check_generator, check_shrinker, gens};

// Topology, boundary variant, query form, payload, fresh spelling.
type Input = (u8, u8, u8, u8, u8);

fn stream(limits: Input) -> impl Gen<Value = Input> {
    (
        gens::int(0..=limits.0),
        gens::int(0..=limits.1),
        gens::int(0..=limits.2),
        gens::int(0..=limits.3),
        gens::int(0..=limits.4),
    )
}

fn measure(x: &Input) -> u64 {
    [x.0, x.1, x.2, x.3, x.4].into_iter().map(u64::from).sum()
}

fn emit((a, b, c, d, e): Input) {
    println!("{a} {b} {c} {d} {e}");
}

fn main() {
    let mut args = std::env::args().skip(1);
    let (name, limits) = match args.next().as_deref() {
        Some("array") => ("transfer2-array", (1, 3, 2, 68, 31)),
        Some("dynamic") => ("transfer2-dynamic", (1, 3, 2, 57, 31)),
        Some("lifetime") => ("transfer2-lifetime", (2, 3, 2, 53, 31)),
        Some("paired") => ("transfer2-paired", (1, 4, 2, 47, 31)),
        _ => panic!("expected a transfer family"),
    };
    let cfg = Config::default().name(name).seed(83712509).no_regressions();
    let valid = |x: &Input| {
        x.0 <= limits.0 && x.1 <= limits.1 && x.2 <= limits.2 && x.3 <= limits.3 && x.4 <= limits.4
    };
    match args.next().as_deref() {
        Some("draw") => check(&cfg.tests(6), stream(limits), emit).assert_passed(),
        Some("check") => {
            let cfg = cfg.tests(4096);
            check_generator(&cfg, stream(limits), valid).assert_passed();
            check_shrinker(&cfg, stream(limits), valid, measure).assert_passed();
        }
        Some("shrink") => {
            let mut p = || args.next().unwrap().parse::<u8>().unwrap();
            let x = (p(), p(), p(), p(), p());
            assert!(valid(&x));
            for y in stream(limits).shrink_candidates(&x) {
                assert!(valid(&y) && measure(&y) < measure(&x));
                if (y.0, y.1, y.2) == (x.0, x.1, x.2) {
                    emit(y);
                }
            }
        }
        _ => panic!("expected draw, check or shrink"),
    }
}

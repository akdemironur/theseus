use ephyra::{Config, Gen, check, check_generator, check_shrinker, gens};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::thread;

#[path = "differential/comparison.rs"]
mod comparison;
use comparison::Evidence;

#[path = "../native.rs"]
mod drivers;
use drivers::{clang, invoke, native, native_exit, timed};

struct Runner {
    lean: PathBuf,
    gcc: String,
    clang: String,
    hits: RefCell<BTreeMap<String, usize>>,
    exact_sets: Cell<usize>,
    node_cutoffs: Cell<usize>,
    header: Option<PathBuf>,
    include: Option<PathBuf>,
    selector: Option<PathBuf>,
    extra: &'static [&'static str],
    gcc_o2_extra: &'static [&'static str],
}

// These families have only normal outcomes. A cutoff cannot certify equality,
// even if the search already found every expected value.
fn exact_outcomes(stdout: &[u8], allowed: &[u8]) -> bool {
    let Ok(text) = std::str::from_utf8(stdout) else {
        return false;
    };
    let mut lines = text.lines();
    let mut missing: BTreeSet<_> = allowed.iter().map(|n| format!("ok {n}")).collect();
    !missing.is_empty()
        && lines.next() == Some("complete")
        && lines.all(|line| missing.remove(line))
        && missing.is_empty()
}

fn singleton_cutoff(stdout: &[u8], expected: u8) -> bool {
    stdout == format!("incomplete nodes\nok {expected}\n").as_bytes()
}

#[test]
fn exact_outcome_reports() {
    let complete = b"complete\nok 0\nok 255\n";
    let clean = Evidence::parse(Some(0), complete, Some(0));
    assert!(clean.describe(Some(0)).contains("witnessed"));
    assert!(clean.describe(Some(255)).contains("witnessed"));
    assert!(
        clean
            .describe(Some(1))
            .contains("excluded by the complete modeled set")
    );
    assert!(clean.describe(None).contains("inconclusive"));
    assert!(clean.oracle_check(&[255, 0]).contains(" agrees "));
    assert!(clean.oracle_check(&[255]).contains("disagrees"));
    assert!(clean.oracle_check(&[0, 1, 255]).contains("disagrees"));
    assert!(clean.oracle_check(&[]).contains("inconclusive"));
    // D21 instrumented rollback needs more steps than the diagnostic
    // search budget. Preserve both independent sources of positive evidence.
    for report in [
        &b"incomplete fuel nodes\n"[..],
        b"incomplete fuel nodes\nok 2\n",
        b"incomplete nodes\nub overflow\n",
    ] {
        let cut = Evidence::parse(Some(6), report, Some(1));
        assert!(cut.describe(Some(1)).contains("witnessed by fixed"));
        assert!(cut.describe(Some(1)).contains("inconclusive"));
        assert!(cut.describe(Some(3)).contains("inconclusive"));
        assert!(cut.oracle_check(&[1]).contains("inconclusive"));
        if report.ends_with(b"ok 2\n") {
            assert!(cut.describe(Some(2)).contains("witnessed in the model"));
        }
    }
    for (status, report, fixed) in [
        (Some(0), &complete[..], None),
        (Some(0), complete, Some(42)),
        (None, complete, Some(0)),
        (Some(6), complete, Some(0)),
        (Some(0), b"complete\n", Some(0)),
        (Some(0), b"complete\nok 0\nok 0\n", Some(0)),
        (Some(0), b"complete\nok 0\nok +2\n", Some(0)),
        (Some(0), b"complete\nok 0\nx\n", Some(0)),
        (Some(0), b"complete\nok 0\n\xff\n", Some(0)),
        (Some(0), b"complete\nok 0", Some(0)),
        (Some(2), b"unsupported input\n", Some(0)),
    ] {
        let msg = Evidence::parse(status, report, fixed).describe(Some(1));
        assert!(msg.contains("inconclusive"), "{msg}");
    }
    for (code, report, reason) in [
        (6, "incomplete nodes\nok 0\n", "cutoff"),
        (6, "incomplete fuel arity\nok 0\n", "cutoff"),
        (6, "incomplete fuel\nok 0\nub overflow\n", "UB reachable"),
        (0, "complete\nok 0\nok 256\n", "non-byte"),
        (0, "complete\nok -1\nok 0\n", "non-byte"),
        (0, "complete\nok 0\nub overflow\n", "UB reachable"),
        (0, "complete\nok 0\nunsupported feature\n", "unsupported"),
        (0, "complete\nok 0\nterminate uncaught\n", "termination"),
    ] {
        let info = Evidence::parse(Some(code), report.as_bytes(), Some(0));
        assert!(info.oracle_check(&[0]).contains("inconclusive"), "{report}");
        assert!(info.describe(Some(0)).contains("witnessed"), "{report}");
        let missing = info.describe(Some(1));
        assert!(
            missing.contains("inconclusive") && missing.contains(reason),
            "{missing}"
        );
    }
    assert!(singleton_cutoff(b"incomplete nodes\nok 42\n", 42));
    for report in [
        "complete\nok 42\n",
        "incomplete nodes\n",
        "incomplete fuel\nok 42\n",
        "incomplete nodes\nok 1\n",
        "incomplete nodes\nok 42\nok 1\n",
        "incomplete nodes\nok 42\nub overflow\n",
    ] {
        assert!(!singleton_cutoff(report.as_bytes(), 42), "{report}");
    }
    assert!(exact_outcomes(b"complete\nok 10\nok 1\n", &[1, 10]));
    for report in [
        "incomplete nodes\nok 1\nok 10\n",
        "complete\nok 1\n",
        "complete\nok 1\nok 10\nok 11\n",
        "complete\nok 1\nok 10\nok 1\n",
        "complete\nok 1\nok 10\nub overflow\n",
        "complete\nok 1\nok 10\nunsupported feature\n",
        "complete\nok 1\nok 10\nterminate uncaught\n",
        "complete\nok 1\nok 266\n",
    ] {
        assert!(!exact_outcomes(report.as_bytes(), &[1, 10]), "{report}");
    }
}

impl Runner {
    fn new() -> Self {
        let lean = env::var_os("THESEUS")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/theseus")
            });
        assert!(
            lean.is_file(),
            "build the CLI with lake build first ({lean:?})"
        );
        let gcc = env::var("CXX").unwrap_or_else(|_| "g++".into());
        let clang = clang();
        for compiler in [&gcc, &clang] {
            let version = invoke(Command::new(compiler).arg("--version"));
            assert!(version.status.success(), "{compiler} --version failed");
            eprintln!(
                "{compiler}: {}",
                String::from_utf8_lossy(&version.stdout)
                    .lines()
                    .next()
                    .unwrap()
            );
        }
        Self {
            lean,
            gcc,
            clang,
            hits: RefCell::default(),
            exact_sets: Cell::default(),
            node_cutoffs: Cell::default(),
            header: None,
            include: None,
            selector: None,
            extra: &[],
            gcc_o2_extra: &[],
        }
    }

    fn with_native_flags(mut self, extra: &'static [&'static str]) -> Self {
        self.extra = extra;
        self
    }

    fn with_header(mut self, path: &str) -> Self {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
        self.header = Some(path.canonicalize().expect("missing library header"));
        self.include = self.header.as_ref().unwrap().parent().map(Path::to_owned);
        self
    }

    fn with_include(mut self, path: &str) -> Self {
        assert!(self.header.is_some());
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
        self.include = Some(path.canonicalize().expect("missing include root"));
        self
    }

    fn with_selector(mut self, path: &str) -> Self {
        assert!(self.header.is_some());
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
        self.selector = Some(path.canonicalize().expect("missing template selector"));
        self
    }

    fn link(&self, command: &mut Command, interface: Option<&Path>) {
        if let Some(header) = &self.header {
            assert!(interface.is_none());
            command
                .arg("--include")
                .arg(self.include.as_ref().unwrap())
                .arg("--link")
                .arg(header);
            if let Some(selector) = &self.selector {
                command.arg("--instantiate").arg(selector);
            }
        }
        if let Some(module) = interface {
            command.arg("--module").arg(module);
        }
    }

    fn interpret(&self, source: &Path) -> Output {
        self.interpret_files(source, None)
    }

    fn interpret_files(&self, source: &Path, interface: Option<&Path>) -> Output {
        let mut command = timed(&self.lean);
        command.env("CLANGXX", &self.clang).arg("--trace");
        self.link(&mut command, interface);
        let output = invoke(command.arg(source));
        let mut hits = self.hits.borrow_mut();
        for line in String::from_utf8_lossy(&output.stderr).lines() {
            if let Some(name) = line.strip_prefix("rule ") {
                *hits.entry(name.to_owned()).or_default() += 1;
            }
        }
        output
    }

    fn compare(&self, family: &str, source: &str, allowed: &[u8]) {
        self.compare_files(family, source, None, allowed);
    }

    // Preserve the fixed-policy trace and four independent native checks.
    // Then ask whether every permitted result appears in the full search.
    fn compare_all(&self, family: &str, source: &str, allowed: &[u8]) {
        self.compare(family, source, allowed);
        self.require_complete(family, source, allowed, self.explore(source));
    }

    fn explore(&self, source: &str) -> Output {
        self.explore_with_limits(source, 500_000, 2_000)
    }

    fn explore_with_limits(&self, source: &str, nodes: usize, fuel: usize) -> Output {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.cpp");
        fs::write(&path, source).unwrap();
        invoke(&mut self.explore_command(&path, None, nodes, fuel))
    }

    fn explore_command(
        &self,
        path: &Path,
        interface: Option<&Path>,
        nodes: usize,
        fuel: usize,
    ) -> Command {
        let mut cmd = timed(&self.lean);
        cmd.env("CLANGXX", &self.clang).args([
            "--all",
            "--nodes",
            &nodes.to_string(),
            "--fuel",
            &fuel.to_string(),
        ]);
        self.link(&mut cmd, interface);
        cmd.arg(path);
        cmd
    }

    // Loops and row destruction can exhaust the node budget
    // after the fixed result has been reached. Require that exact witness,
    // reject any extra outcome, and count these separately from exact sets.
    fn compare_bounded_singleton(&self, family: &str, source: &str, expected: u8) {
        // The exact four-element trace needs over 2,400 fixed steps.
        self.compare_singleton_with_fuel(family, source, expected, 3_000);
    }

    fn compare_singleton_with_fuel(&self, family: &str, source: &str, expected: u8, fuel: usize) {
        self.compare(family, source, &[expected]);
        let output = self.explore_with_limits(source, 500_000, fuel);
        if output.status.code() == Some(6) && singleton_cutoff(&output.stdout, expected) {
            self.node_cutoffs.set(self.node_cutoffs.get() + 1);
        } else {
            self.require_complete(family, source, &[expected], output);
        }
    }

    fn coalesced_exact(&self, family: &str, source: &str, expected: u8) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.cpp");
        fs::write(&path, source).unwrap();
        let mut cmd = timed(&self.lean);
        cmd.env("CLANGXX", &self.clang).args([
            "--all",
            "--coalesce",
            "--nodes",
            "500000",
            "--fuel",
            "100000",
        ]);
        self.link(&mut cmd, None);
        let output = invoke(cmd.arg(&path));
        if !output.status.success()
            || !output.stderr.is_empty()
            || !exact_outcomes(&output.stdout, &[expected])
        {
            ephyra::signature(format!("{family} coalesced search"));
            panic!("{source}\nexpected complete set [{expected}], Theseus --coalesce {output:?}");
        }
    }

    fn require_complete(&self, family: &str, source: &str, allowed: &[u8], output: Output) {
        if output.status.code() == Some(6) {
            ephyra::signature(format!("{family} Lean exploration cutoff"));
            panic!("{source}\ninconclusive search, Theseus --all {output:?}");
        }
        if !output.status.success() || !exact_outcomes(&output.stdout, allowed) {
            ephyra::signature(format!("{family} Lean outcome set"));
            panic!("{source}\nexpected complete set {allowed:?}, Theseus --all {output:?}");
        }
        self.exact_sets.set(self.exact_sets.get() + 1);
    }

    fn compare_files(&self, family: &str, source: &str, interface: Option<&str>, allowed: &[u8]) {
        ephyra::classify(true, family);
        let dir = tempfile::tempdir().unwrap();
        let module = interface.map(|text| {
            let path = dir.path().join("counter.cppm");
            fs::write(&path, text).unwrap();
            path
        });
        let path = dir.path().join(if interface.is_some() {
            "main.cpp"
        } else {
            "test.cpp"
        });
        fs::write(&path, source).unwrap();
        let variants = [
            (&self.gcc, "-O0"),
            (&self.gcc, "-O2"),
            (&self.clang, "-O0"),
            (&self.clang, "-O2"),
        ];
        let (lean, native_results) = thread::scope(|scope| {
            let jobs = variants
                .iter()
                .enumerate()
                .map(|(i, &(compiler, opt))| {
                    let binary = dir.path().join(format!("run{i}"));
                    let source = &path;
                    let mut flags = self.extra.to_vec();
                    if let Some(include) = &self.include {
                        flags.extend(["-I", include.to_str().unwrap()]);
                    }
                    if i == 1 {
                        flags.extend_from_slice(self.gcc_o2_extra);
                    }
                    let interface = module.as_deref();
                    scope.spawn(move || match interface {
                        Some(unit) => modules::native(compiler, i >= 2, opt, unit, source, None),
                        None => native(compiler, opt, &flags, source, binary),
                    })
                })
                .collect::<Vec<_>>();
            (
                self.interpret_files(&path, module.as_deref()),
                jobs.into_iter()
                    .map(|j| j.join().unwrap())
                    .collect::<Vec<_>>(),
            )
        });
        let answer = String::from_utf8_lossy(&lean.stdout);
        let value = answer
            .trim()
            .strip_prefix("ok ")
            .and_then(|v| v.parse::<u8>().ok());
        if allowed.len() > 1 {
            ephyra::classify(
                true,
                format!("Lean {:?} | native {native_results:?}", value),
            );
        }
        let bad_native = native_results
            .iter()
            .position(|r| !r.as_ref().is_ok_and(|n| allowed.contains(n)));
        if bad_native.is_some()
            || !lean.status.success()
            || !value.is_some_and(|n| allowed.contains(&n))
        {
            let reason = match bad_native {
                Some(i) => format!("native {:?}", variants[i]),
                None => format!(
                    "Lean {}",
                    answer.split_whitespace().next().unwrap_or("crash")
                ),
            };
            ephyra::signature(format!("{family} {reason}"));
            let prefix = interface.unwrap_or("");
            let mut detail = String::new();
            if bad_native.is_some() {
                // Reuse the exact input paths, including any module interface.
                // Never compile or execute another native sample while diagnosing.
                let fixed =
                    value.filter(|n| lean.status.success() && answer == format!("ok {n}\n"));
                let search = self
                    .explore_command(&path, module.as_deref(), 500_000, 2_000)
                    .output();
                let evidence = match search {
                    Ok(ref out) if out.stderr.is_empty() => {
                        Evidence::parse(out.status.code(), &out.stdout, fixed)
                    }
                    _ => Evidence::unavailable("search failed or wrote diagnostics"),
                };
                detail.push_str("Raw native oracle mismatch. C++ conformance requires review of semantic coverage, translation, definedness, standard interpretation and target assumptions.\n");
                detail.push_str(&format!("  {}\n", evidence.oracle_check(allowed)));
                for ((compiler, opt), sample) in variants.iter().zip(&native_results) {
                    let verdict = evidence.describe(sample.as_ref().ok().copied());
                    detail.push_str(&format!("  {compiler} {opt} {verdict}\n"));
                }
                detail.push_str(&format!(
                    "Theseus --all --nodes 500000 --fuel 2000 {search:?}\n"
                ));
            }
            panic!(
                "{prefix}{source}\nallowed {allowed:?}, Theseus {answer:?} ({})\n{variants:?} {native_results:?} extra={:?} gcc_o2_extra={:?}\n{detail}{}",
                lean.status,
                self.extra,
                self.gcc_o2_extra,
                String::from_utf8_lossy(&lean.stderr)
            );
        }
    }

    fn report(&self, report: ephyra::Report) {
        eprintln!("{report}");
        if self.node_cutoffs.get() > 0 {
            eprintln!("Lean incomplete node searches {}", self.node_cutoffs.get());
        }
        if self.exact_sets.get() > 0 {
            eprintln!("Lean exact outcome sets {}", self.exact_sets.get());
        }
        eprintln!("Lean rule hits {:?}", self.hits.borrow());
        report.assert_passed();
        assert!(
            !self.hits.borrow().is_empty(),
            "no --trace rule lines received"
        );
    }
}

fn config(name: &str, tests: u64) -> Config {
    Config::default()
        .name(name)
        .tests(tests)
        .seed(20261218)
        // Repeated failures do not advance Ephyra's count of successful draws.
        .timeout(std::time::Duration::from_secs(180))
        .failures(8)
}

#[ephyra::generator]
fn byte_result(n: &u16) -> bool {
    *n <= 255
}

#[ephyra::generator(byte_result)]
fn literals() -> impl Gen<Value = u16> {
    gens::int(0..=255)
}

#[test]
fn literal_generator() {
    check_generator(&config("literals", 4096), literals(), byte_result).assert_passed();
    check_shrinker(
        &config("literal_shrinker", 4096),
        literals(),
        byte_result,
        |n| u64::from(*n),
    )
    .assert_passed();
}

#[test]
fn returns() {
    let runner = Runner::new();
    let report = check(&config("returns", 16), literals(), |n| {
        runner.compare(
            "return",
            &format!("int main() {{ return {n}; }}"),
            &[n as u8],
        );
    });
    runner.report(report);
}

// Literal returns never reach the implicit return or normal block exits.
#[test]
fn fallthrough() {
    let runner = Runner::new();
    runner.report(check(&config("fallthrough", 8), gens::int(0u8..=8), |n| {
        let nested = format!("{}{}", "{".repeat(n.into()), "}".repeat(n.into()));
        runner.compare("fallthrough", &main_body(&nested), &[0]);
    }));
}

#[path = "differential/programs.rs"]
mod programs;
use programs::{MEMORY, OBJECTS, SCALARS, main_body, memory, object, scalar};

// Tuple shrinkers reduce one field at a time. The family is part of a failure's
// signature so a different template cannot replace the failing operation.
type Input = (u8, u8, u8, bool);

fn inputs(count: u8) -> impl Gen<Value = Input> {
    (
        gens::int(0..count),
        gens::int(0..=63),
        gens::int(0..=8),
        gens::bool(),
    )
}

fn weight(&(kind, a, n, flag): &Input) -> u64 {
    u64::from(kind) + u64::from(a) + u64::from(n) + u64::from(flag)
}

#[ephyra::generator]
fn scalar_domain(p: &Input) -> bool {
    p.0 < SCALARS && p.1 < 64 && p.2 <= 8
}

#[ephyra::generator(scalar_domain)]
fn scalar_inputs() -> impl Gen<Value = Input> {
    inputs(SCALARS)
}

#[ephyra::generator]
fn memory_domain(p: &Input) -> bool {
    p.0 < MEMORY && p.1 < 64 && p.2 <= 8
}

#[ephyra::generator(memory_domain)]
fn memory_inputs() -> impl Gen<Value = Input> {
    inputs(MEMORY)
}

#[ephyra::generator]
fn object_domain(p: &Input) -> bool {
    p.0 < OBJECTS && p.1 < 64 && p.2 <= 8
}

#[ephyra::generator(object_domain)]
fn object_inputs() -> impl Gen<Value = Input> {
    inputs(OBJECTS)
}

#[test]
fn program_generators() {
    check_generator(
        &config("object_generator", 4096),
        object_inputs(),
        object_domain,
    )
    .assert_passed();
    check_shrinker(
        &config("object_shrinker", 4096),
        object_inputs(),
        object_domain,
        weight,
    )
    .assert_passed();
    check_generator(
        &config("scalar_generator", 4096),
        scalar_inputs(),
        scalar_domain,
    )
    .assert_passed();
    check_shrinker(
        &config("scalar_shrinker", 4096),
        scalar_inputs(),
        scalar_domain,
        weight,
    )
    .assert_passed();
    check_generator(
        &config("memory_generator", 4096),
        memory_inputs(),
        memory_domain,
    )
    .assert_passed();
    check_shrinker(
        &config("memory_shrinker", 4096),
        memory_inputs(),
        memory_domain,
        weight,
    )
    .assert_passed();
}

#[test]
fn scalars() {
    let runner = Runner::new();
    runner.report(check(
        &config("scalars", 64),
        scalar_inputs(),
        |(i, a, n, f)| {
            let (source, expected) = scalar(i, a, n, f);
            runner.compare(&format!("scalar {i}"), &source, &[expected]);
        },
    ));
}

#[test]
fn pointers() {
    let runner = Runner::new();
    runner.report(check(
        &config("pointers", 24),
        memory_inputs(),
        |(i, a, n, f)| {
            let (source, expected) = memory(i, a, n, f);
            runner.compare(&format!("memory {i}"), &source, &[expected]);
        },
    ));
}

#[test]
fn objects() {
    let runner = Runner::new();
    runner.report(check(
        &config("objects", 24),
        object_inputs(),
        |(i, a, n, f)| {
            let (source, expected) = object(i, a, n, f);
            runner.compare(&format!("object {i}"), &source, &[expected]);
        },
    ));
}

#[test]
#[ignore = "strict reproducer for GCC PR c++/78734, see DISAGREEMENTS.md"]
fn gcc_pr78734() {
    let runner = Runner::new();
    runner.report(check(
        &config("gcc_pr78734", 8).failures(1),
        gens::int(0u8..=7),
        |i| {
            let source = format!(
                "int pair(int a, int b) {{ return a * 10 + b; }}
int main() {{ int i = {i}; return pair(++i, ++i); }}"
            );
            runner.compare("order", &source, &[11 * i + 12, 11 * i + 21]);
        },
    ));
}

#[test]
#[ignore = "strict minimized reproducer for GCC PR c++/78734"]
fn gcc_pr78734_minimal() {
    Runner::new().compare(
        "prefix comparison",
        include_str!("differential/argument.cpp"),
        &[0],
    );
}

#[test]
#[ignore = "strict placement constructor control for GCC PR c++/78734"]
fn gcc_pr78734_placement() {
    let runner = Runner::new();
    let source = include_str!("../../tests/class_argument_order.cpp");
    let allowed = &[12, 21];
    runner.require_complete(
        "placement arguments",
        source,
        allowed,
        runner.explore(source),
    );
    runner.compare("placement arguments", source, allowed);
}

#[test]
fn argument_order() {
    let runner = Runner::new();
    runner.report(check(
        &config("argument_order", 8),
        gens::int(0u8..=7),
        |i| {
            let source = format!(
                "int pair(int a, int b) {{ return a * 10 + b; }}
int main() {{ int i = {i}; return pair(i++, i++); }}"
            );
            runner.compare_all("postfix arguments", &source, &[11 * i + 1, 11 * i + 10]);
        },
    ));
}

#[path = "differential/tree_order.rs"]
mod tree_order;

// N4861 [expr.call]/8 and [dcl.init.list]/4. Different owners have
// disjoint storage, but argument evaluation may read the other object.
#[test]
fn class_argument_orders() {
    let runner = Runner::new();
    runner.compare_all(
        "independent and dependent class replacements",
        include_str!("../../examples/class_order.cpp"),
        &[34, 65],
    );
    for bits in 0..tree_order::CASES {
        let (source, expected) = tree_order::replacement(bits);
        runner.compare_all(
            &format!("nested placement order {bits}"),
            &source,
            &expected,
        );
    }
    runner.report(check(
        &config("class_argument_orders", 32),
        gens::int(0u8..=127),
        |bits| {
            let x = bits % 8;
            let y = (bits / 8) % 8;
            let braced = bits >= 64;
            let (open, close) = if braced { ("{", "}") } else { ("(", ")") };
            let source = format!(
                "#include <new>
struct X {{ int n; X(int v) : n(v) {{}} }};
struct Pair {{
  int value;
  Pair(X* a, X* b) : value(10 * a->n + b->n) {{}}
}};
int main() {{
  X x(0); X y(0); X& a = x; X& b = y;
  Pair p(::new (&a) X({x}), ::new (&b) X({y}));
  if (p.value != {x} * 10 + {y}) return 255;
  Pair q{open}::new (&a) X(y.n + 1), ::new (&b) X(x.n + 1){close};
  return q.value;
}}"
            );
            // Left first gives (y+1, y+2), right first (x+2, x+1).
            // The scores are distinct modulo 11 and never exceed 98.
            let scores = [11 * y + 12, 11 * x + 21];
            let (label, count) = if braced {
                ("braced class replacements", 1)
            } else {
                ("parenthesized class replacements", 2)
            };
            runner.compare_all(label, &source, &scores[..count]);
        },
    ));
}

#[test]
fn memory_diagnostics() {
    check_ub(&[
        ("int* p = nullptr; return *p;", "null pointer"),
        ("int x[2] = {1, 2}; return x[2];", "out-of-bounds access"),
        (
            "int x[2] = {1, 2}; int* p = x + 3; return 0;",
            "pointer arithmetic outside array",
        ),
        (
            "int* p = new int(3); delete p; return *p;",
            "object outside its lifetime",
        ),
        (
            "int* p = new int(3); delete p; delete p; return 0;",
            "object outside its lifetime",
        ),
        (
            "int* p = new int[2]; delete p; return 0;",
            "mismatched or invalid delete",
        ),
        (
            "int* p = nullptr; { int x = 2; p = &x; } return *p;",
            "object outside its lifetime",
        ),
    ]);
}

#[test]
fn diagnostics() {
    check_ub(&[
        ("int x = 0; return 1 / x;", "division or remainder by zero"),
        ("int x = 0; return 1 % x;", "division or remainder by zero"),
        (
            "int x = 2147483647; return x + 1;",
            "signed integer overflow",
        ),
        (
            "int x = -2147483647 - 1; return x / -1;",
            "signed integer overflow",
        ),
        (
            "int x = -2147483647 - 1; return x % -1;",
            "signed integer overflow",
        ),
        ("int x = 32; return 1 << x;", "invalid shift count"),
        ("int x = -1; return 1 >> x;", "invalid shift count"),
    ]);
}

fn check_ub(cases: &[(&str, &str)]) {
    check_ub_sources(
        cases
            .iter()
            .map(|&(body, msg)| (main_body(body), msg))
            .collect(),
    );
}

fn check_ub_sources(cases: Vec<(String, &str)>) {
    let runner = Runner::new();
    for (source, expected) in &cases {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("ub.cpp");
        fs::write(&path, source).unwrap();
        let result = runner.interpret(&path);
        assert!(
            result.status.code() == Some(3)
                && result.stdout.starts_with(b"ub ")
                && (1..=source.lines().count()).any(|line| {
                    String::from_utf8_lossy(&result.stdout).contains(&format!("ub.cpp:{line}:"))
                })
                && String::from_utf8_lossy(&result.stdout).contains(expected),
            "{source}\n{result:?}"
        );
    }
    eprintln!(
        "{} UB cases, Lean rule hits {:?}",
        cases.len(),
        runner.hits.borrow()
    );
}

#[ephyra::generator]
fn trace_domain(t: &programs::Trace) -> bool {
    t.1.len() <= 10 && t.1.iter().all(|&(op, n)| op < 11 && n < 32)
}

#[ephyra::generator(trace_domain)]
fn traces() -> impl Gen<Value = programs::Trace> {
    (
        gens::int(0..=u32::MAX),
        gens::vec((gens::int(0..=10), gens::int(0..=31))).len(0..=10),
    )
}

#[test]
fn trace_generator() {
    check_generator(&config("trace_generator", 4096), traces(), trace_domain).assert_passed();
    check_shrinker(
        &config("trace_shrinker", 4096),
        traces(),
        trace_domain,
        |(x, ops)| {
            u64::from(*x)
                + ops
                    .iter()
                    .map(|&(a, b)| 1 + u64::from(a) + u64::from(b))
                    .sum::<u64>()
        },
    )
    .assert_passed();
}

#[test]
fn assignments() {
    let runner = Runner::new();
    runner.report(check(&config("assignments", 16), traces(), |t| {
        let (source, expected) = programs::trace(t);
        runner.compare("assignments", &source, &[expected]);
    }));
}

// The initial scalar and object generators missed brk and promote. Distinguish
// early destruction (2a + 2), missed cleanup (2a), and correct cleanup (2a + 1).
#[test]
fn exit_cleanup() {
    let runner = Runner::new();
    runner.report(check(
        &config("exit_cleanup", 8),
        gens::int(0u8..=63),
        |a| {
            let source = format!(
                "struct G {{ int& x; G(int& y) : x(y) {{}} ~G() {{ ++x; }} }};
int main() {{ int x = {a}; while (x < 64) {{ G g = G(x); x *= 2; break; }} return x; }}"
            );
            runner.compare("break and cleanup", &source, &[2 * a + 1]);
        },
    ));
}

#[ephyra::generator]
fn mixed_domain(p: &Input) -> bool {
    p.0 < programs::MIXED && p.1 < 64 && p.2 <= 8
}

#[ephyra::generator(mixed_domain)]
fn mixed_inputs() -> impl Gen<Value = Input> {
    inputs(programs::MIXED)
}

#[test]
fn mixed_generator() {
    check_generator(
        &config("mixed_generator", 4096),
        mixed_inputs(),
        mixed_domain,
    )
    .assert_passed();
    check_shrinker(
        &config("mixed_shrinker", 4096),
        mixed_inputs(),
        mixed_domain,
        weight,
    )
    .assert_passed();
}

#[test]
fn combinations() {
    let runner = Runner::new();
    runner.report(check(
        &config("combinations", 24),
        mixed_inputs(),
        |(i, a, n, flag)| {
            let (source, allowed) = programs::mixed(i, a, n, flag);
            if allowed.len() > 1 {
                runner.compare_all(&format!("mixed {i}"), &source, &allowed);
            } else {
                runner.compare(&format!("mixed {i}"), &source, &allowed);
            }
        },
    ));
}

// Random selection can miss an entire family. Test all templates once at
// fixed bounds in addition to the independent random draws and shrinking.
#[test]
fn scalar_sweep() {
    let runner = Runner::new();
    for i in 0..SCALARS {
        let (source, expected) = scalar(i, 40, 8, true);
        runner.compare(&format!("scalar {i}"), &source, &[expected]);
    }
    eprintln!(
        "{SCALARS} fixed cases, Lean rule hits {:?}",
        runner.hits.borrow()
    );
}

#[test]
fn heap_cleanup() {
    let runner = Runner::new();
    runner.report(check(
        &config("heap_cleanup", 8),
        gens::int(0u8..=63),
        |a| {
            let source = format!(
                "struct Guard {{
  int& x;
  Guard(int& n) : x(n) {{ ++x; }}
  ~Guard() {{ x += 2; }}
}};
int main() {{ int n = {a}; Guard* p = new Guard(n); delete p; return n; }}"
            );
            runner.compare("heap cleanup", &source, &[a + 3]);
        },
    ));
}

#[test]
fn member_initializers() {
    let runner = Runner::new();
    runner.report(check(
        &config("member_initializers", 8),
        gens::int(0u8..=63),
        |a| {
            let source = format!(
                "struct A {{ int x = {a}; int y = x + 1; A() {{}} }};
int main() {{ A a; return a.y; }}"
            );
            runner.compare("member initializers", &source, &[a + 1]);
        },
    ));
}

// LP64 offsets in bytes are 0, 4, 8, 16, 24, 25, 28, 32, 40. No raw address
// is observable. Test equality separately from order, which compares actual
// member pointers, never a one-past pointer to an unrelated object.
#[test]
fn member_layout() {
    let runner = Runner::new();
    runner.report(check(
        &config("member_layout", 8),
        gens::int(0u8..=63),
        |mask| {
            let mut source = String::from(
                "struct S { int a, b; unsigned long c, d; bool e, f;
  int g; unsigned long h; bool i; };
int main() { S s{};
",
            );
            let pairs = [
                ('a', 'b', true),
                ('c', 'd', true),
                ('e', 'f', true),
                ('b', 'g', false),
                ('d', 'h', false),
                ('f', 'i', false),
            ];
            for (bit, (x, y, adjacent)) in pairs.into_iter().enumerate() {
                let equality = mask & (1 << bit) == 0;
                let op = if equality { "==" } else { "!=" };
                let expected = equality == adjacent;
                source.push_str(&format!(
                    "  if ((&s.{x} + 1 {op} &s.{y}) != {expected}) return {};\n",
                    bit + 1
                ));
            }
            source.push_str(
                "  if (!(&s.a < &s.b && &s.g > &s.b)) return 7;
  if (!(&s.c < &s.d && &s.h > &s.d)) return 8;
  if (!(&s.e < &s.f && &s.i > &s.f)) return 9;
  return 0;
}",
            );
            runner.compare("member layout", &source, &[0]);
        },
    ));
}

// The parameter's temporary survives initialization of r. Its lifetime
// is not extended by the returned reference, so never read r afterward.
#[test]
fn indirect_reference() {
    let runner = Runner::new();
    runner.report(check(
        &config("indirect_reference", 8),
        gens::int(0u8..=63),
        |n| {
            let source = format!(
                "const int& id(const int& x) {{ return x; }}
int main() {{ const int& r = id({n}); return {n}; }}"
            );
            runner.compare("indirect reference", &source, &[n]);
        },
    ));
}

#[path = "differential/lifetimes.rs"]
mod lifetimes;

#[path = "differential/bases.rs"]
mod bases;

// Give each family its own seed/replay name and generated Ephyra self-check.
// All use the same bounded argument tuple, but have different source templates.
macro_rules! checked_inputs {
    ($domain:ident, $inputs:ident, $generator:ident, $count:path, $label:literal) => {
        #[ephyra::generator]
        fn $domain(p: &Input) -> bool {
            p.0 < $count && p.1 < 64 && p.2 <= 8
        }

        #[ephyra::generator($domain)]
        fn $inputs() -> impl Gen<Value = Input> {
            inputs($count)
        }

        #[test]
        fn $generator() {
            check_generator(&config(stringify!($generator), 4096), $inputs(), $domain)
                .assert_passed();
            check_shrinker(
                &config(concat!($label, "_shrinker"), 4096),
                $inputs(),
                $domain,
                weight,
            )
            .assert_passed();
        }
    };
}

macro_rules! program_property {
    ($domain:ident, $inputs:ident, $generator:ident, $property:ident,
     $count:path, $render:path, $label:literal $(, $flag:literal)*) => {
        checked_inputs!($domain, $inputs, $generator, $count, $label);

        #[test]
        fn $property() {
            let runner = Runner::new().with_native_flags(&[$($flag),*]);
            runner.report(check(
                &config(stringify!($property), 64),
                $inputs(),
                |(i, a, n, flag)| {
                    let (source, expected) = $render(i, a, n, flag);
                    runner.compare(&format!("{} {i}", $label), &source, &[expected]);
                },
            ));
        }
    };
}

program_property!(
    member_domain,
    member_inputs,
    member_generator,
    nested_members,
    lifetimes::MEMBERS,
    lifetimes::member,
    "member"
);
program_property!(
    array_domain,
    array_inputs,
    array_generator,
    record_arrays,
    lifetimes::ARRAYS,
    lifetimes::record_array,
    "array"
);
program_property!(
    exception_domain,
    exception_inputs,
    exception_generator,
    partial_construction,
    lifetimes::EXCEPTIONS,
    lifetimes::exception,
    "exception"
);
program_property!(
    base_domain,
    base_inputs,
    base_generator,
    base_conversions,
    bases::BASES,
    bases::base,
    "base"
);
program_property!(
    dispatch_domain,
    dispatch_inputs,
    dispatch_generator,
    virtual_dispatch,
    bases::DISPATCH,
    bases::dispatch,
    "dispatch"
);

#[path = "differential/language.rs"]
mod language;

program_property!(
    template_domain,
    template_inputs,
    template_generator,
    function_templates,
    language::TEMPLATES,
    language::specialization,
    "template"
);

program_property!(
    floating_domain,
    floating_inputs,
    floating_generator,
    floating_point,
    language::FLOATS,
    language::floating,
    "floating",
    "-ffp-contract=off"
);

#[test]
fn template_diagnostics() {
    check_ub_sources(language::invalid_specializations());
}

#[test]
fn floating_diagnostics() {
    check_ub_sources(language::invalid_floating());
}

// Constructor-only cases missed the separate aggregate transition.
#[test]
fn aggregate_initialization() {
    let runner = Runner::new();
    runner.report(check(
        &config("aggregate_initialization", 8),
        gens::int(0u8..=63),
        |n| {
            let source = format!(
                "struct Part {{ int n; Part(int k) : n(k) {{}} ~Part() {{}} }};
struct Owner {{ Part p; int v=p.n+1; }};
int main() {{ Owner a{{{{{n}}}}}; return a.v; }}"
            );
            runner.compare("aggregate initialization", &source, &[n + 1]);
        },
    ));
    assert!(runner.hits.borrow().contains_key("aggregate"));
}

#[test]
fn expired_members() {
    check_ub_sources(lifetimes::expired_members());
}

#[test]
fn array_diagnostics() {
    check_ub_sources(lifetimes::invalid_arrays());
}

#[test]
fn exception_diagnostics() {
    check_ub_sources(lifetimes::expired_exceptions());
}

#[test]
fn base_diagnostics() {
    let mut cases = bases::expired_bases();
    cases.push((
        "struct B { ~B() {} }; struct D : B {}; int main() { B* b = new D; delete b; return 0; }"
            .into(),
        "delete through a nonvirtual base",
    ));
    check_ub_sources(cases);
}

#[test]
fn dispatch_diagnostics() {
    check_ub_sources(bases::expired_dispatch());
}

// A call to std::terminate is a separate outcome. No native binary is built.
#[test]
fn termination() {
    const ESCAPE: &str = "exception escaped cleanup during unwinding";
    let cases = [
        (
            include_str!("../../tests/nested_rollback_escape.cpp"),
            ESCAPE,
        ),
        (
            include_str!("../../tests/class_cleanup_sibling.cpp"),
            ESCAPE,
        ),
        (include_str!("../../tests/class_cleanup_object.cpp"), ESCAPE),
        (include_str!("../../tests/class_cleanup_bound.cpp"), ESCAPE),
        (
            include_str!("../../tests/class_cleanup_rethrow.cpp"),
            ESCAPE,
        ),
        ("int main() { throw 1; }", "no matching handler"),
        (
            "struct E{}; int main() { throw E{}; }",
            "no matching handler",
        ),
        (
            "struct E { ~E() { throw 2; } }; int main() { try { throw E{}; } catch (...) {} }",
            "exception escaped a non-throwing function",
        ),
        (
            "struct E { ~E() noexcept(false) { throw 2; } }; int main() { try { try { throw E{}; } catch (...) { throw 1; } } catch (int) {} }",
            "exception escaped cleanup during unwinding",
        ),
        ("int main() { throw; }", "rethrow without an active handler"),
        (
            "void fail() noexcept { throw 1; } int main() { try { fail(); } catch (...) { return 1; } }",
            "exception escaped a non-throwing function",
        ),
        (
            "struct G { ~G() { throw 2; } }; int main() { try { G g; } catch (...) { return 1; } }",
            "exception escaped a non-throwing function",
        ),
        (
            "struct G { ~G() noexcept(false) { throw 2; } }; int main() { try { G g; throw 1; } catch (...) { return 1; } }",
            "exception escaped cleanup during unwinding",
        ),
    ];
    let runner = Runner::new();
    for (source, reason) in cases {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("terminate.cpp");
        fs::write(&path, source).unwrap();
        let result = runner.interpret(&path);
        assert_eq!(result.status.code(), Some(5), "{source}\n{result:?}");
        assert_eq!(
            String::from_utf8_lossy(&result.stdout).trim(),
            format!("terminate {reason}"),
            "{source}\n{result:?}"
        );
    }
    eprintln!(
        "{} termination cases, Lean rule hits {:?}",
        cases.len(),
        runner.hits.borrow()
    );
}

program_property!(
    constant_domain,
    constant_inputs,
    constant_generator,
    constant_evaluation,
    language::CONSTANTS,
    language::constant,
    "constant"
);

// A non-constant initializer of a constexpr variable is ill-formed. Check the
// diagnostic during translation, never by running one of the rejected inputs.
#[test]
fn rejected_constants() {
    let runner = Runner::new();
    for source in language::REJECTED_CONSTANTS {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("constant.cpp");
        fs::write(&path, source).unwrap();
        for compiler in [&runner.gcc, &runner.clang] {
            let result = invoke(
                timed(compiler)
                    .args(["-std=c++20", "-pedantic-errors", "-fsyntax-only"])
                    .arg(&path),
            );
            let diagnostic = String::from_utf8_lossy(&result.stderr);
            assert!(
                result.status.code() == Some(1)
                    && diagnostic.contains("constant.cpp:1:")
                    && (diagnostic.contains("constant expression")
                        || diagnostic.contains("constexpr")),
                "{compiler}\n{source}\n{result:?}"
            );
        }
        let result = runner.interpret(&path);
        let text = String::from_utf8_lossy(&result.stdout);
        assert!(
            result.status.code() == Some(2)
                && text.starts_with("unsupported Clang rejected input:")
                && text.contains("constant.cpp:1:")
                && text.contains("constant expression"),
            "{source}\n{result:?}"
        );
    }
    assert!(
        runner.hits.borrow().is_empty(),
        "rejected source reached execution"
    );
}

#[path = "differential/modules.rs"]
mod modules;

checked_inputs!(
    module_domain,
    module_inputs,
    module_generator,
    modules::SHAPES,
    "module"
);

#[test]
fn module_imports() {
    let runner = Runner::new();
    runner.report(check(
        &config("module_imports", 16),
        module_inputs(),
        |(i, a, k, flag)| {
            let (unit, source, value) = modules::source(i, a, k, flag);
            runner.compare_files(&format!("module {i}"), &source, Some(&unit), &[value]);
        },
    ));
}

#[test]
fn hidden_module_names() {
    let runner = Runner::new();
    for (source, name) in modules::REJECTED {
        let dir = tempfile::tempdir().unwrap();
        let interface = dir.path().join("counter.cppm");
        let importer = dir.path().join("main.cpp");
        fs::write(&interface, modules::HIDDEN).unwrap();
        fs::write(&importer, source).unwrap();
        for (compiler, clang) in [(&runner.gcc, false), (&runner.clang, true)] {
            modules::native(compiler, clang, "-O0", &interface, &importer, Some(name)).unwrap();
        }
        let result = runner.interpret_files(&importer, Some(&interface));
        let message = String::from_utf8_lossy(&result.stdout);
        assert!(
            result.status.code() == Some(2)
                && message.starts_with("unsupported ")
                && message.contains("main.cpp:")
                && message.contains(name),
            "{source}\n{result:?}"
        );
    }
    assert!(
        runner.hits.borrow().is_empty(),
        "rejected importer reached execution"
    );
}

#[test]
fn call_schedules() {
    let runner = Runner::new();
    // Keep all four effects and the grouping of the additions. The helpers
    // have no internal operand or argument choices to multiply the search.
    let (_, expected) = programs::scheduled_calls(0);
    assert_eq!(expected.len(), 24);
    let source = include_str!("differential/four_calls.cpp");
    let family = "four single-argument calls";
    runner.compare(family, source, &expected);
    // Distinct variable designations and additions now interleave too.
    // Even finding all 24 results under the old budget is inconclusive.
    runner.require_complete(
        family,
        source,
        &expected,
        runner.explore_with_limits(source, 1_000_000, 2_000),
    );
    runner.report(check(
        &config("call_schedules", 8),
        gens::int(0u8..=5),
        |offset| {
            let (source, allowed) = programs::scheduled_calls(offset);
            assert_eq!(allowed.len(), 24);
            runner.compare("four call order", &source, &allowed);
        },
    ));
}

#[path = "differential/library.rs"]
mod library;

checked_inputs!(
    library_domain,
    library_inputs,
    library_generator,
    library::ARRAYS,
    "library"
);

#[test]
fn standard_arrays() {
    let runner = Runner::new();
    runner.report(check(
        &config("standard_arrays", 16),
        library_inputs(),
        |(i, a, k, flag)| {
            let (source, expected) = library::array(i, a, k, flag);
            runner.compare(&format!("standard array {i}"), &source, &[expected]);
        },
    ));
}

#[test]
fn standard_bounds() {
    check_ub_sources(library::bounds());
}

#[test]
fn publication() {
    let runner = Runner::new().with_native_flags(&["-pthread"]);
    runner.report(check(
        &config("publication", 8),
        gens::int(1u8..=255),
        |payload| {
            let source = library::publication(payload, "release", "acquire");
            runner.compare_all("publication", &source, &[0, payload]);
        },
    ));
}

#[test]
fn publication_diagnostics() {
    check_ub_sources(library::races());
}

// A throwing destructor can transfer control to the handler surrounding a
// return or break. The pending jump must not bypass that handler.
#[test]
fn throwing_destructors() {
    let runner = Runner::new();
    runner.report(check(
        &config("throwing_destructors", 8),
        (gens::int(2u8..=254), gens::bool()),
        |(code, returning)| {
            let (exit, body) = if returning {
                (
                    "return",
                    "try { X x; return 1; } catch (int n) { return n; }",
                )
            } else {
                (
                    "break",
                    "for (int i=0; i<1; ++i) { try { X x; break; } catch (int n) { return n; } }",
                )
            };
            let source = format!(
                "struct X {{ ~X() noexcept(false) {{ throw {code}; }} }};
int main() {{
  {body}
  return 0;
}}"
            );
            runner.compare(&format!("throw on {exit}"), &source, &[code]);
        },
    ));
}

// [basic.link] The module and importer can have same-named internal
// functions. Keep the two result ranges disjoint even while shrinking.
#[test]
fn module_internal_linkage() {
    let runner = Runner::new();
    runner.report(check(
        &config("module_internal_linkage", 8),
        module_inputs(),
        |(kind, a, k, _)| {
            if kind == 3 {
                // Clang puts this reference in array_filler, outside inner.
                let unit = format!("export module counter;\nexport int counterState={a};\n");
                let source = "import counter;\nint main(){int a[2]={counterState}; return a[0];}";
                runner.compare_files("module partial array", source, Some(&unit), &[a]);
                return;
            }
            let module_value = a + 16;
            let local_value = k + 1;
            let unit = format!(
                "export module counter;
static int inside() {{ return {module_value}; }}
export int seen() {{ return inside(); }}
"
            );
            let source = format!(
                "import counter;
static int inside() {{ return {local_value}; }}
int main() {{ return seen(); }}"
            );
            runner.compare_files(
                "module internal linkage",
                &source,
                Some(&unit),
                &[module_value],
            );
        },
    ));
}

#[test]
#[ignore = "strict Clang 22 module-local code generation reproducer, see DISAGREEMENTS.md"]
fn clang_module_linkage() {
    Runner::new().compare_files(
        "Clang module internal linkage",
        include_str!("differential/clang_modules/main.cpp"),
        Some(include_str!("differential/clang_modules/counter.cppm")),
        &[1],
    );
}

#[path = "differential/member_arrays.rs"]
mod member_arrays;

program_property!(
    member_array_domain,
    member_array_inputs,
    member_array_generator,
    member_array_lifetimes,
    member_arrays::SHAPES,
    member_arrays::member_array,
    "member array"
);

#[test]
fn member_array_diagnostics() {
    check_ub_sources(member_arrays::invalid());
}

program_property!(
    copy_array_domain,
    copy_array_inputs,
    copy_array_generator,
    large_array_copies,
    member_arrays::COPY_SHAPES,
    member_arrays::copy_array,
    "array copy"
);

#[path = "differential/zero_init.rs"]
mod zero_init;

checked_inputs!(
    zero_domain,
    zero_inputs,
    zero_generator,
    zero_init::SHAPES,
    "value initialization"
);

fn check_zero_initialization(runner: Runner) {
    runner.report(check(
        &config("recursive_zero_initialization", 64),
        zero_inputs(),
        |(i, a, n, heap)| {
            let (source, expected) = zero_init::value_initialization(i, a, n, heap);
            runner.compare(&format!("value initialization {i}"), &source, &[expected]);
        },
    ));
}

#[test]
fn recursive_zero_initialization() {
    // GCC 15.2 discards the owner's initial zero in some inlined subobject
    // constructors. Keep the four comparisons and the original oracle.
    let mut runner = Runner::new();
    runner.gcc_o2_extra = &["-fno-lifetime-dse"];
    eprintln!("Recursive zero-initialization only: GCC -O2 also uses -fno-lifetime-dse");
    check_zero_initialization(runner);
}

#[test]
#[ignore = "strict unmodified GCC -O2 campaign for the recursive zero-initialization discrepancy"]
fn gcc_zero_lifetime_campaign() {
    check_zero_initialization(Runner::new());
}

#[test]
#[ignore = "strict GCC 15.2 zero-initialization reproducer, see DISAGREEMENTS.md"]
fn gcc_zero_lifetime_minimal() {
    Runner::new().compare(
        "value initialization of an array with reference members",
        include_str!("differential/zero_lifetime.cpp"),
        &[0],
    );
}

#[test]
fn default_init_diagnostics() {
    check_ub_sources(zero_init::invalid());
}

#[test]
fn aggregate_result_object() {
    let runner = Runner::new();
    runner.compare(
        "single same-type aggregate initializer",
        "struct R{int x;};int main(){R r{R{42}};return r.x;}",
        &[42],
    );
    eprintln!("Lean rule hits {:?}", runner.hits.borrow());
}

#[path = "differential/default_members.rs"]
mod default_members;

program_property!(
    defaults_domain,
    defaults_inputs,
    defaults_generator,
    default_member_initializers,
    default_members::SHAPES,
    default_members::defaults,
    "default member initializer"
);

#[path = "differential/matrices.rs"]
mod matrices;

program_property!(
    matrix_domain,
    matrix_inputs,
    matrix_generator,
    multidimensional_members,
    matrices::SHAPES,
    matrices::matrix,
    "multidimensional member"
);

#[test]
fn matrix_diagnostics() {
    check_ub_sources(matrices::invalid());
}

#[path = "differential/d21.rs"]
mod d21;
#[path = "differential/local_arrays.rs"]
mod local_arrays;
#[path = "differential/trace_check.rs"]
mod trace_check;

program_property!(
    local_array_domain,
    local_array_inputs,
    local_array_generator,
    standalone_arrays,
    local_arrays::SHAPES,
    local_arrays::local_array,
    "standalone array"
);

#[test]
fn exact_lifetime_histories() {
    let runner = Runner::new();
    for (source, accept) in trace_check::mutations() {
        runner.compare("lifetime word mutation", &source, &[u8::from(accept)]);
    }
    // Cover every local/heap case even if a seed misses one. At 34,0
    // the old digest accepted missing and duplicate final destruction.
    for heap in [false, true] {
        for kind in 9..=11 {
            let (source, expected) = local_arrays::local_array(kind, 34, 0, heap);
            runner.compare("exact array lifetime", &source, &[expected]);
        }
    }
    runner.compare("repair and automatic cleanup", &local_arrays::reuse(), &[1]);
    runner.compare(
        "lifetime trace example",
        include_str!("../../examples/lifetime_trace.cpp"),
        &[42],
    );
    runner.compare_all(
        "runtime row bound",
        include_str!("../../tests/heap_runtime_failure.cpp"),
        &[3],
    );
    eprintln!("Lean exact outcome sets {}", runner.exact_sets.get());
    eprintln!("Lean rule hits {:?}", runner.hits.borrow());
}

#[test]
fn exact_local_rollback_model() {
    // The historical compiler discrepancy is exercised separately. Keep
    // both exact cross-row traces required on the ordinary model run.
    let runner = Runner::new();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("rollback.cpp");
    for kind in [10, 11] {
        let source = local_arrays::exact_cross_row(kind);
        fs::write(&path, &source).unwrap();
        let out = runner.interpret(&path);
        assert!(
            out.status.success() && out.stdout == b"ok 1\n",
            "{source}\n{out:?}"
        );
    }
}

#[test]
#[ignore = "strict GCC 15.2 braced new[] with a constant bound, see D21"]
fn heap_braced_failure() {
    Runner::new().compare(
        "constant row bound",
        include_str!("../../tests/heap_braced_failure.cpp"),
        &[3],
    );
}

#[test]
#[ignore = "strict GCC 15.2 local array rollback, see D21"]
fn gcc_row_exact_explicit() {
    Runner::new().compare(
        "explicit cross-row trace",
        &local_arrays::exact_cross_row(10),
        &[1],
    );
}

#[test]
#[ignore = "strict GCC 15.2 local array rollback, see D21"]
fn gcc_row_exact_default() {
    Runner::new().compare(
        "default cross-row trace",
        &local_arrays::exact_cross_row(11),
        &[1],
    );
}

#[test]
fn standalone_array_diagnostics() {
    check_ub_sources(local_arrays::invalid());
}

#[test]
#[ignore = "strict GCC 15.2 local array unwind reproducer, see D21"]
fn gcc_row_cleanup_minimal() {
    Runner::new().compare(
        "local array destructor count",
        include_str!("../../tests/standalone_unwind.cpp"),
        &[3],
    );
}

#[test]
#[ignore = "strict GCC 15.2 local array construction across rows, see D21"]
fn gcc_row_cleanup_campaign() {
    let runner = Runner::new();
    runner.report(check(
        &config("gcc_row_cleanup_campaign", 64),
        inputs(14), // Preserve the discovery corpus before the temporary-array extension.
        |(kind, a, k, heap)| {
            let (source, expected) = d21::original(kind, a, k, heap);
            runner.compare(&format!("standalone array {kind}"), &source, &[expected]);
        },
    ));
}

#[path = "differential/local_init.rs"]
mod local_init;

checked_inputs!(
    local_init_domain,
    local_init_inputs,
    local_init_generator,
    local_init::ORIGINAL_SHAPES,
    "local initialization"
);

#[test]
fn local_initialization() {
    let runner = Runner::new();
    runner.report(check(
        &config("local_initialization", 64),
        local_init_inputs(),
        |(kind, a, k, flag)| {
            let (source, expected) = local_init::local_init(kind, a, k, flag);
            let family = format!("local initialization {kind}");
            if matches!(kind, 4 | 7 | 15) {
                runner.compare_bounded_singleton(&family, &source, expected);
            } else {
                runner.compare_all(&family, &source, &[expected]);
            }
        },
    ));
}

checked_inputs!(
    first_write_domain,
    first_write_inputs,
    first_write_generator,
    local_init::FIRST_WRITES,
    "first write"
);

#[test]
fn first_writes() {
    let runner = Runner::new();
    runner.report(check(
        &config("first_writes", 64),
        first_write_inputs(),
        |(index, a, k, flag)| {
            let kind = local_init::ORIGINAL_SHAPES + index;
            let (source, expected) = local_init::local_init(kind, a, k, flag);
            runner.compare_all(&format!("first write {kind}"), &source, &[expected]);
        },
    ));
}

#[test]
fn local_init_diagnostics() {
    check_ub_sources(local_init::invalid());
}

#[path = "differential/inplace.rs"]
mod inplace;

program_property!(
    inplace_domain,
    inplace_inputs,
    inplace_generator,
    inplace_initialization,
    inplace::SHAPES,
    inplace::inplace,
    "in-place initialization"
);

#[test]
fn inplace_diagnostics() {
    check_ub_sources(inplace::invalid());
}

#[test]
#[ignore = "strict Clang 22 temporary cleanup order reproducer, see D26"]
fn clang_inplace_cleanup_minimal() {
    Runner::new().compare(
        "temporary destructor after scalar initialization",
        inplace::REDUCED,
        &[42],
    );
}

#[test]
#[ignore = "strict Clang 22 temporary cleanup during scalar initialization, see D26"]
fn clang_inplace_cleanup_campaign() {
    let runner = Runner::new();
    runner.report(check(
        &config("clang_inplace_cleanup_campaign", 64),
        inplace_inputs(),
        |(kind, a, k, flag)| {
            let (source, expected) = if kind == 6 {
                inplace::cleanup(a, k, flag)
            } else {
                inplace::inplace(kind, a, k, flag)
            };
            runner.compare(
                &format!("in-place initialization {kind}"),
                &source,
                &[expected],
            );
        },
    ));
}

#[path = "differential/member_phases.rs"]
mod member_phases;

program_property!(
    member_phase_domain,
    member_phase_inputs,
    member_phase_generator,
    member_initialization_phases,
    member_phases::SHAPES,
    member_phases::member_phase,
    "member initialization phase"
);

#[test]
fn member_phase_diagnostics() {
    check_ub_sources(member_phases::invalid());
}

#[test]
#[ignore = "strict Clang 22 aggregate default member cleanup reproducer, see D28"]
fn clang_default_member_cleanup_minimal() {
    Runner::new().compare(
        "default member temporary in an aggregate",
        member_phases::REDUCED,
        &[42],
    );
}

#[test]
#[ignore = "strict Clang 22 default member cleanup across an aggregate array, see D28"]
fn clang_default_member_cleanup_array() {
    let runner = Runner::new();
    runner.report(check(
        &config("clang_default_member_cleanup_array", 64).failures(1),
        inputs(14), // Keep the D28 replay sequence from before the D31 extension.
        |(kind, a, k, flag)| {
            let (source, expected) = if kind == 11 {
                member_phases::strict_array(a, k, flag)
            } else {
                member_phases::member_phase(kind, a, k, flag)
            };
            runner.compare(
                &format!("member initialization phase {kind}"),
                &source,
                &[expected],
            );
        },
    ));
}

#[path = "differential/base_phases.rs"]
mod base_phases;

program_property!(
    base_phase_domain,
    base_phase_inputs,
    base_phase_generator,
    base_initialization_phases,
    base_phases::SHAPES,
    base_phases::base_phase,
    "base initialization phase"
);

#[test]
fn base_phase_diagnostics() {
    check_ub_sources(base_phases::invalid());
}

#[path = "differential/retained.rs"]
mod retained;

program_property!(
    retained_domain,
    retained_inputs,
    retained_generator,
    retained_subobject_storage,
    retained::SHAPES,
    retained::retained,
    "retained subobject storage"
);

#[test]
fn retained_diagnostics() {
    check_ub_sources(retained::invalid());
}

#[path = "differential/whole.rs"]
mod whole;

checked_inputs!(
    whole_domain,
    whole_inputs,
    whole_generator,
    whole::SHAPES,
    "whole-array comparison"
);

#[test]
fn whole_array_comparisons() {
    let runner = Runner::new();
    runner.report(check(
        &config("whole_array_comparisons", 64),
        whole_inputs(),
        |(kind, a, k, reverse)| {
            let (source, allowed) = whole::whole(kind, a, k, reverse);
            runner.compare_all(&format!("whole-array comparison {kind}"), &source, &allowed);
        },
    ));
}

#[path = "differential/placement.rs"]
mod placement;

checked_inputs!(
    placement_domain,
    placement_inputs,
    placement_generator,
    placement::SHAPES,
    "scalar replacement"
);

#[test]
fn scalar_replacement() {
    let runner = Runner::new();
    runner.compare_all(
        "effect before throwing placement initializer and retry",
        include_str!("../../examples/placement_retry.cpp"),
        &[42],
    );
    runner.report(check(
        &config("scalar_replacement", 64),
        placement_inputs(),
        |(kind, a, k, explicit)| {
            let (source, expected) = placement::placement(kind, a, k, explicit);
            runner.compare_all(&format!("scalar replacement {kind}"), &source, &[expected]);
        },
    ));
}

#[test]
fn placement_diagnostics() {
    check_ub_sources(placement::invalid());
}

checked_inputs!(
    reference_placement_domain,
    reference_placement_inputs,
    reference_placement_generator,
    placement::REFERENCE_SHAPES,
    "reference placement"
);

#[test]
fn reference_placement() {
    let runner = Runner::new();
    runner.report(check(
        &config("reference_placement", 64),
        reference_placement_inputs(),
        |(kind, a, k, explicit)| {
            let (source, expected) = placement::reference(kind, a, k, explicit);
            runner.compare_all(&format!("reference placement {kind}"), &source, &[expected]);
        },
    ));
}

#[test]
fn reference_placement_diagnostics() {
    check_ub_sources(placement::reference_invalid());
}

#[path = "differential/class_placement.rs"]
mod class_placement;

checked_inputs!(
    class_placement_domain,
    class_placement_inputs,
    class_placement_generator,
    class_placement::SHAPES,
    "class placement"
);

#[test]
fn class_replacement() {
    let runner = Runner::new();
    runner.compare_all(
        "reconstruction after a throwing destructor",
        include_str!("../../tests/class_destructor_retry.cpp"),
        &[42],
    );
    // [dcl.init.list]/4 fixes the order even for a constructor.
    let braced =
        include_str!("../../tests/class_argument_order.cpp").replace("X(++i, ++i)", "X{++i, ++i}");
    runner.compare_all("braced replacement arguments", &braced, &[12]);
    runner.report(check(
        &config("class_replacement", 64),
        class_placement_inputs(),
        |(kind, a, k, explicit)| {
            let (source, expected) = class_placement::replacement(kind, a, k, explicit);
            runner.compare_all(&format!("class placement {kind}"), &source, &[expected]);
        },
    ));
}

#[test]
fn class_placement_diagnostics() {
    check_ub_sources(class_placement::invalid());
}

checked_inputs!(
    class_reference_domain,
    class_reference_inputs,
    class_reference_generator,
    class_placement::REFERENCE_SHAPES,
    "class reference placement"
);

#[test]
fn class_reference_placement() {
    let runner = Runner::new();
    runner.report(check(
        &config("class_reference_placement", 64),
        class_reference_inputs(),
        |(kind, a, k, explicit)| {
            let (source, expected) = class_placement::reference(kind, a, k, explicit);
            runner.compare_all(
                &format!("class reference placement {kind}"),
                &source,
                &[expected],
            );
        },
    ));
}

#[test]
fn class_reference_diagnostics() {
    check_ub_sources(class_placement::reference_invalid());
}

#[path = "differential/class_member_placement.rs"]
mod class_member_placement;

checked_inputs!(
    class_member_domain,
    class_member_inputs,
    class_member_generator,
    class_member_placement::SHAPES,
    "class member placement"
);

#[test]
fn class_member_replacement() {
    let runner = Runner::new();
    runner.compare_all(
        "unused deleted default constructor",
        include_str!("../../examples/deleted_default.cpp"),
        &[42],
    );
    runner.report(check(
        &config("class_member_replacement", 64),
        class_member_inputs(),
        |(kind, a, k, explicit)| {
            let (source, expected) = class_member_placement::replacement(kind, a, k, explicit);
            runner.compare_all(
                &format!("class member placement {kind}"),
                &source,
                &[expected],
            );
        },
    ));
}

#[test]
fn class_member_diagnostics() {
    check_ub_sources(class_member_placement::invalid());
}

#[test]
#[ignore = "strict local cleanup after a temporary destructor throws, see D65"]
fn local_temporary_throw() {
    Runner::new().compare_all(
        "local cleanup after a temporary destructor throws",
        include_str!("../../tests/local_temporary_throw.cpp"),
        &[1],
    );
}

#[test]
#[ignore = "strict member cleanup after a temporary destructor throws, see D65"]
fn member_temporary_throw() {
    Runner::new().compare_all(
        "member cleanup after a temporary destructor throws",
        include_str!("../../tests/member_temporary_throw.cpp"),
        &[1],
    );
}

#[test]
#[ignore = "strict replacement cleanup after a temporary destructor throws, see D65"]
fn replacement_temporary_throw() {
    Runner::new().compare_all(
        "replacement cleanup after a temporary destructor throws",
        include_str!("../../tests/replacement_temporary_throw.cpp"),
        &[23],
    );
}

#[path = "differential/nested_rollback.rs"]
mod nested_rollback;

checked_inputs!(
    nested_rollback_domain,
    nested_rollback_inputs,
    nested_rollback_generator,
    nested_rollback::SHAPES,
    "nested rollback"
);

#[test]
fn nested_rollback_orders() {
    let runner = Runner::new();
    runner.compare_all(
        "throw before any member is built",
        include_str!("../../tests/rollback_before_first.cpp"),
        &[0],
    );
    runner.compare_all(
        "throw after one adopted leaf",
        include_str!("../../tests/rollback_before_last.cpp"),
        &[2],
    );
    runner.compare_all(
        "two adopted leaves",
        include_str!("../../examples/nested_rollback.cpp"),
        &[42],
    );
    runner.report(check(
        &config("nested_rollback_orders", 24),
        nested_rollback_inputs(),
        |(kind, a, k, reversed)| {
            let (source, result) = nested_rollback::defined(kind, a, k, reversed);
            runner.compare_all(
                &format!("nested rollback {kind} reversed={reversed}"),
                &source,
                &[result],
            );
        },
    ));
}

#[path = "differential/class_exceptions.rs"]
mod class_exceptions;

checked_inputs!(
    class_exception_domain,
    class_exception_inputs,
    class_exception_generator,
    class_exceptions::SHAPES,
    "class exception"
);

#[test]
fn class_exception_lifetimes() {
    let runner = Runner::new();
    for (label, source) in [
        (
            "exception caught inside a member destructor during rollback",
            include_str!("../../tests/class_cleanup_caught.cpp"),
        ),
        (
            "nested class rethrow",
            include_str!("../../examples/class_exception.cpp"),
        ),
        (
            "identity at constructor entry",
            include_str!("../../tests/exception_matching.cpp"),
        ),
        (
            "interrupt return",
            include_str!("../../tests/exception_return.cpp"),
        ),
        (
            "reactivate outer exception",
            include_str!("../../tests/exception_dtor_rethrow.cpp"),
        ),
    ] {
        runner.compare_all(label, source, &[42]);
    }
    runner.compare_all(
        "first throwing call",
        include_str!("../../tests/exception_choice.cpp"),
        &[1, 2],
    );
    runner.report(check(
        &config("class_exception_lifetimes", 64),
        class_exception_inputs(),
        |(kind, a, k, flag)| {
            let (source, result) = class_exceptions::class_exceptions(kind, a, k, flag);
            runner.compare_all(&format!("class exception {kind}"), &source, &[result]);
        },
    ));
}

#[test]
fn class_exception_diagnostics() {
    let cases = [
        (
            "E* p=nullptr; try { throw E{1}; } catch(E& x) { p=&x; } return p->n;",
            "outside its lifetime",
        ),
        (
            "int* p=nullptr; try { throw E{1}; } catch(E& x) { p=&x.n; } *p=1;",
            "outside its lifetime",
        ),
        (
            "int* p=nullptr; try { try { throw E{1}; } catch(E& x) { p=&x.n; throw; } } catch(...) {} return *p;",
            "outside its lifetime",
        ),
        (
            "try { throw E{1}; } catch(E& x) { delete &x; }",
            "mismatched or invalid delete",
        ),
    ];
    check_ub_sources(
        cases
            .into_iter()
            .map(|(body, diagnostic)| {
                (
                    format!("struct E {{ int n; }}; int main() {{ {body} }}"),
                    diagnostic,
                )
            })
            .collect(),
    );
}

// N4861 [except.throw]/5. Syntax only, with the same source in both
// frontends. Report all accepting configurations even if the first fails.
#[test]
#[ignore = "strict hypothetical exception copy check, see D35"]
fn exception_copy_requirement() {
    let runner = Runner::new();
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("exception_copy.cpp");
    fs::write(&src, include_str!("../../tests/exception_copy.cpp")).unwrap();
    let lean = runner.interpret(&src);
    assert_eq!(lean.status.code(), Some(2), "{lean:?}");
    let mut accepted = Vec::new();
    for compiler in [&runner.gcc, &runner.clang] {
        for opt in ["-O0", "-O2"] {
            let result = invoke(
                timed(compiler)
                    .args([
                        "-std=c++20",
                        "-pedantic-errors",
                        "-ffp-contract=off",
                        opt,
                        "-fsyntax-only",
                    ])
                    .arg(&src),
            );
            if result.status.success() {
                accepted.push(format!("{compiler} {opt}"));
            } else {
                let diagnostic = String::from_utf8_lossy(&result.stderr);
                assert!(
                    result.status.code() == Some(1)
                        && diagnostic.contains("exception_copy.cpp:")
                        && diagnostic.contains("deleted"),
                    "{compiler} {result:?}"
                );
            }
        }
    }
    assert!(
        accepted.is_empty(),
        "accepted a deleted hypothetical copy in {accepted:?}"
    );
}

#[path = "differential/nested_calls.rs"]
mod nested_calls;

checked_inputs!(
    nested_call_domain,
    nested_call_inputs,
    nested_call_generator,
    nested_calls::SHAPES,
    "nested call"
);

#[test]
fn nested_call_orders() {
    let runner = Runner::new();
    runner.compare_all(
        "one child and a sibling",
        include_str!("../../examples/nested_calls.cpp"),
        &[27, 30, 54],
    );
    runner.report(check(
        &config("nested_call_orders", 64),
        nested_call_inputs(),
        |(kind, a, k, pointer)| {
            let (source, results) = nested_calls::nested_calls(kind, a, k, pointer);
            runner.compare_all(&format!("nested call {kind}"), &source, &results);
        },
    ));
}

#[path = "differential/unions.rs"]
mod unions;

checked_inputs!(
    union_domain,
    union_inputs,
    union_generator,
    unions::SHAPES,
    "union"
);

#[test]
fn union_lifetimes() {
    let runner = Runner::new();
    runner.compare_all(
        "reactivate a field",
        include_str!("../../examples/union.cpp"),
        &[42],
    );
    runner.compare_all(
        "throw before activation",
        include_str!("../../tests/union_throw.cpp"),
        &[42],
    );
    runner.compare_all(
        "throw after activation",
        include_str!("../../tests/union_cleanup.cpp"),
        &[42],
    );
    runner.report(check(
        &config("union_lifetimes", 64),
        union_inputs(),
        |(kind, a, k, flag)| {
            let (source, result) = unions::unions(kind, a, k, flag);
            runner.compare_all(&format!("union {kind}"), &source, &[result]);
        },
    ));
}

#[test]
fn union_diagnostics() {
    let inactive = "read of inactive union member";
    let mut cases = vec![
        (
            include_str!("../../tests/union_inactive.cpp").to_owned(),
            inactive,
        ),
        (
            "union U{int x;}; int main(){U u{u.x};return u.x;}".to_owned(),
            "outside its lifetime",
        ),
    ];
    for body in [
        "U u; return u.x;",
        "U u{}; return u.y;",
        "U u{.y=1}; return u.x;",
        "U u{1}; u.y=2; u.x=3; return u.y;",
        "U u{1}; u.y=u.y+1; return u.y;",
        "U u{1}; U v; v.y=2; return u.y;",
        "U u{1}; {U u; return u.x;}",
        "U u{1}; try{u.y=fail();}catch(int n){return u.y;} return 0;",
    ] {
        cases.push((
            format!("union U{{int x;int y;}}; int fail(){{throw 3;}} int main(){{{body}}}"),
            inactive,
        ));
    }
    check_ub_sources(cases);
}

#[path = "differential/evaluation_order.rs"]
mod evaluation_order;

checked_inputs!(
    evaluation_order_domain,
    evaluation_order_inputs,
    evaluation_order_generator,
    evaluation_order::SHAPES,
    "evaluation order"
);

#[test]
fn evaluation_orders() {
    let runner = Runner::new();
    for (label, source) in [
        (
            "delayed conversion",
            include_str!("../../examples/order_load.cpp"),
        ),
        (
            "by-value capture",
            include_str!("../../examples/order_load_id.cpp"),
        ),
    ] {
        runner.compare_all(label, source, &[1, 2]);
    }
    runner.report(check(
        &config("evaluation_orders", 64),
        evaluation_order_inputs(),
        |(kind, a, k, reverse)| {
            let (source, results) = evaluation_order::defined(kind, a, k, reverse);
            runner.compare_all(&format!("evaluation order {kind}"), &source, &results);
        },
    ));
}

// Never send these sources to a native compiler for execution. Only the
// modeled traces are checked. UB is a distinct observation, not an exit code.
#[test]
fn evaluation_order_faults() {
    let runner = Runner::new();
    let zero = "division or remainder by zero";
    let overflow = "signed integer overflow";
    let mut count = 0;
    let mut check = |source: &str, caught: bool, fault: Option<&str>| {
        let output = runner.explore(source);
        assert_ne!(
            output.status.code(),
            Some(6),
            "{source}\ninconclusive search {output:?}"
        );
        assert!(output.status.success(), "{source}\n{output:?}");
        let mut expected = Vec::new();
        if caught {
            expected.push("ok 42".to_owned());
        }
        if let Some(kind) = fault {
            // The faulting operator's source range starts at the call f().
            let before = &source[..source.rfind("f()").unwrap()];
            let line = before.lines().count();
            let col = before.lines().last().unwrap().len() + 1;
            expected.push(format!("ub {line}:{col}: {kind}"));
        }
        let mut lines = std::str::from_utf8(&output.stdout).unwrap().lines();
        assert_eq!(lines.next(), Some("complete"), "{source}\n{output:?}");
        let mut actual: Vec<_> = lines
            .map(|line| {
                if let Some(path) = line.strip_prefix("ub ") {
                    let (_, location) = path.rsplit_once("/test.cpp:").unwrap();
                    format!("ub {location}")
                } else {
                    line.to_owned()
                }
            })
            .collect();
        actual.sort_unstable();
        assert_eq!(actual, expected, "{source}");
        count += 1;
    };
    check(
        include_str!("../../examples/order_fault_left.cpp"),
        true,
        Some(zero),
    );
    check(
        include_str!("../../examples/order_fault_right.cpp"),
        true,
        Some(zero),
    );
    for (expr, caught, fault) in [
        ("f() % g() + h()", true, Some(zero)),
        ("h() + f() % g()", true, Some(zero)),
        ("(f() + 1) + h()", true, Some(overflow)),
        ("h() + (f() + 1)", true, Some(overflow)),
        ("(h(), f() / g())", true, None),
        ("(f() / g(), h())", false, Some(zero)),
        ("h() && f() / g()", true, None),
        ("f() / g() && h()", false, Some(zero)),
    ] {
        let source = format!(
            "int f() {{ return 2147483647; }}
int g() {{ return 0; }}
int h() {{ throw 1; }}
int main() {{ try {{ return {expr}; }} catch (int) {{ return 42; }} }}"
        );
        check(&source, caught, fault);
    }
    eprintln!("Lean-only evaluation order sets {count}");
}

#[path = "differential/converted_calls.rs"]
mod converted_calls;

checked_inputs!(
    converted_call_domain,
    converted_call_inputs,
    converted_call_generator,
    converted_calls::SHAPES,
    "converted call"
);

#[test]
fn converted_call_orders() {
    let runner = Runner::new();
    runner.compare_all(
        "pointer value",
        include_str!("../../examples/argument_conversion.cpp"),
        &[3, 6, 7, 19],
    );
    runner.compare_all(
        "reference to pointer",
        include_str!("../../tests/converted_reference.cpp"),
        &[6, 7, 19],
    );
    runner.compare_all(
        "throw the captured value",
        include_str!("../../tests/converted_throw.cpp"),
        &[11, 51, 55, 77],
    );
    runner.report(check(
        &config("converted_call_orders", 64),
        converted_call_inputs(),
        |(kind, a, k, reverse)| {
            let (source, results) = converted_calls::converted_calls(kind, a, k, reverse);
            runner.compare_all(&format!("converted call {kind}"), &source, &results);
        },
    ));
}

#[path = "differential/extended.rs"]
mod extended;

checked_inputs!(
    extended_domain,
    extended_inputs,
    extended_generator,
    extended::SHAPES,
    "extended temporary"
);

#[test]
fn extended_lifetimes() {
    let runner = Runner::new();
    runner.compare_all(
        "recursive lifetime extension",
        include_str!("../../examples/recursive_lifetime.cpp"),
        &[42],
    );
    runner.compare_all(
        "ordinary and extended temporaries",
        include_str!("../../tests/extended_members.cpp"),
        &[42],
    );
    runner.compare_all(
        "array of reference holders",
        include_str!("../../tests/extended_array.cpp"),
        &[42],
    );
    runner.report(check(
        &config("extended_lifetimes", 64),
        extended_inputs(),
        |(kind, a, k, toggle)| {
            let (source, result) = extended::extended(kind, a, k, toggle);
            runner.compare_all(&format!("extended temporary {kind}"), &source, &[result]);
        },
    ));
}

#[test]
fn extended_diagnostics() {
    check_ub_sources(extended::invalid());
}

#[test]
#[ignore = "strict named aggregate and extended temporary cleanup order, see D39"]
fn named_aggregate_cleanup() {
    Runner::new().compare_all(
        "named aggregate and reference member",
        include_str!("../../tests/extended_order.cpp"),
        &[42],
    );
}

#[test]
#[ignore = "strict array initialization failure and extended temporary cleanup, see D40"]
fn extended_array_failure() {
    Runner::new().compare_all(
        "throw after the first reference member",
        include_str!("../../tests/extended_failure.cpp"),
        &[42],
    );
}

#[path = "differential/prvalues.rs"]
mod prvalues;

checked_inputs!(
    prvalue_domain,
    prvalue_inputs,
    prvalue_generator,
    prvalues::SHAPES,
    "prvalue"
);

#[test]
fn prvalue_lifetimes() {
    let runner = Runner::new();
    runner.compare_all(
        "ordinary argument beside extended temporary",
        include_str!("../../examples/prvalue_argument.cpp"),
        &[42],
    );
    runner.report(check(
        &config("prvalue_lifetimes", 64),
        prvalue_inputs(),
        |(kind, a, k, toggle)| {
            let (source, result) = prvalues::prvalues(kind, a, k, toggle);
            runner.compare_all(&format!("prvalue {kind}"), &source, &[result]);
        },
    ));
}

// D41 and D42. Check both branches of each disputed shape against the
// language oracle alone. Keep these runs outside native and trace totals.
#[test]
fn prvalue_results_lean_only() {
    let runner = Runner::new();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("prvalue.cpp");
    let run = |args: &[&str]| {
        invoke(
            timed(&runner.lean)
                .env("CLANGXX", &runner.clang)
                .args(args)
                .arg(&path),
        )
    };
    let mut failures = Vec::new();
    for kind in 0..prvalues::STRICT {
        for toggle in [false, true] {
            let (source, expected) = prvalues::strict(kind, 0, 0, toggle);
            fs::write(&path, source).unwrap();
            let fixed = run(&[]);
            let all = run(&["--all", "--nodes", "500000", "--fuel", "2000"]);
            if !fixed.status.success()
                || fixed.stdout != format!("ok {expected}\n").as_bytes()
                || !all.status.success()
                || !exact_outcomes(&all.stdout, &[expected])
            {
                failures.push((kind, toggle, expected, fixed, all));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} prvalue cases failed: {failures:?}",
        failures.len()
    );
}

#[test]
#[ignore = "strict Clang prvalue result lifetime, see D41"]
fn clang_prvalue_result() {
    Runner::new().compare_all(
        "same-type aggregate prvalue",
        include_str!("../../tests/prvalue_result.cpp"),
        &[42],
    );
}

#[test]
#[ignore = "strict GCC conditional prvalue lifetime, see D42"]
fn gcc_prvalue_conditional() {
    Runner::new().compare_all(
        "conditional aggregate prvalue",
        include_str!("../../tests/prvalue_conditional.cpp"),
        &[42],
    );
}

#[path = "differential/glvalues.rs"]
mod glvalues;

checked_inputs!(
    glvalue_domain,
    glvalue_inputs,
    glvalue_generator,
    glvalues::SHAPES,
    "glvalue"
);

#[test]
fn glvalue_lifetimes() {
    let runner = Runner::new();
    runner.compare_all(
        "selected glvalue and existing local",
        include_str!("../../examples/selected_lifetime.cpp"),
        &[42],
    );
    runner.compare_all(
        "discarded and selected comma operands",
        include_str!("../../tests/glvalue_comma.cpp"),
        &[42],
    );
    runner.compare_all(
        "reference to a temporary's base",
        include_str!("../../tests/glvalue_base.cpp"),
        &[42],
    );
    runner.compare_all(
        "reference returned by a call",
        include_str!("../../tests/glvalue_call.cpp"),
        &[42],
    );
    runner.report(check(
        &config("glvalue_lifetimes", 64),
        glvalue_inputs(),
        |(kind, a, k, pick)| {
            let (source, result) = glvalues::glvalues(kind, a, k, pick);
            runner.compare_all(&format!("glvalue {kind}"), &source, &[result]);
        },
    ));
}

#[test]
#[ignore = "strict GCC reversed subscript lifetime, see D44"]
fn gcc_reversed_subscript() {
    Runner::new().compare_all(
        "reversed subscript of a temporary array",
        include_str!("../../tests/glvalue_reversed.cpp"),
        &[42],
    );
}

#[test]
#[ignore = "strict GCC zero offset temporary lifetime, see D45"]
fn gcc_zero_offset_temporary() {
    Runner::new().compare_all(
        "indirection after adding zero to a pointer",
        include_str!("../../tests/glvalue_zero_offset.cpp"),
        &[2],
    );
}

#[test]
fn glvalue_diagnostics() {
    check_ub_sources(glvalues::invalid());
}

#[path = "differential/parens.rs"]
mod parens;

checked_inputs!(
    paren_domain,
    paren_inputs,
    paren_generator,
    parens::SHAPES,
    "parenthesized aggregate"
);

#[test]
fn paren_lifetimes() {
    let runner = Runner::new();
    runner.compare_all(
        "temporary bound to a reference element",
        include_str!("../../examples/paren_aggregate.cpp"),
        &[42],
    );
    runner.compare_all(
        "array prefix and inferred bound",
        include_str!("../../examples/paren_array.cpp"),
        &[42],
    );
    runner.compare_all(
        "default and value-initialized suffix",
        include_str!("../../tests/paren_defaults.cpp"),
        &[42],
    );
    runner.compare_all(
        "completed member before throwing initializer",
        include_str!("../../tests/paren_failure.cpp"),
        &[42],
    );
    // [dcl.init]/17.6.2.2 sequences aggregate elements. An ordinary
    // constructor call still has both parameter orders under [expr.call].
    runner.compare_all(
        "aggregate element order",
        include_str!("../../tests/paren_order.cpp"),
        &[1],
    );
    runner.compare_all(
        "constructor argument orders",
        include_str!("../../tests/paren_ctor.cpp"),
        &[1, 10],
    );
    runner.report(check(
        &config("paren_lifetimes", 64),
        paren_inputs(),
        |(kind, a, k, toggle)| {
            let (source, result) = parens::parens(kind, a, k, toggle);
            runner.compare_all(
                &format!("parenthesized aggregate {kind}"),
                &source,
                &[result],
            );
        },
    ));
}

#[test]
fn paren_diagnostics() {
    check_ub_sources(parens::invalid());
}

// Check constraints before evaluating any initializer. Neither compiler
// executes these sources. Clang's rejection must also stop the Lean CLI.
#[test]
fn rejected_aggregate_forms() {
    let runner = Runner::new();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("aggregate.cpp");
    for source in [
        "struct S{int x;}; int main(){S s(1,2);}",
        "int main(){int a[1](1,2);}",
        "struct S{int a[2];}; int main(){S s(1,2);}",
        "struct S{int n;}; int main(){S s{1.75};}",
        "struct S{int n;int& ref;}; int main(){S s(1);}",
        "int main(){auto p=new int[1](1,2);}",
        "int main(){auto p=new int[1]{1,2};}",
        "struct A{A(int){}A()=delete;};int main(){int n=1;auto p=new A[n](A(1));}",
    ] {
        fs::write(&path, source).unwrap();
        for compiler in [&runner.gcc, &runner.clang] {
            let result = invoke(
                timed(compiler)
                    .args(["-std=c++20", "-pedantic-errors", "-fsyntax-only"])
                    .arg(&path),
            );
            assert!(
                result.status.code() == Some(1)
                    && String::from_utf8_lossy(&result.stderr).contains("aggregate.cpp:1:"),
                "{compiler}\n{source}\n{result:?}"
            );
        }
        let result = runner.interpret(&path);
        let text = String::from_utf8_lossy(&result.stdout);
        assert!(
            result.status.code() == Some(2)
                && text.starts_with("unsupported Clang rejected input:")
                && text.contains("aggregate.cpp:1:"),
            "{source}\n{result:?}"
        );
    }
    assert!(runner.hits.borrow().is_empty());
}

#[test]
#[ignore = "strict Clang cleanup inside a parenthesized aggregate, see D28"]
fn paren_default_cleanup() {
    Runner::new().compare_all(
        "full-expression shared by default member initializers",
        include_str!("../../tests/paren_dmi.cpp"),
        &[42],
    );
}

#[test]
#[ignore = "strict GCC omitted class member value-initialization, see D46"]
fn paren_omitted_class() {
    Runner::new().compare_all(
        "omitted member uses its default constructor",
        include_str!("../../tests/paren_value.cpp"),
        &[42],
    );
}

#[test]
#[ignore = "strict nested braced reference member, see D47"]
fn paren_nested_binding() {
    Runner::new().compare_all(
        "outer by-value element containing a reference",
        include_str!("../../tests/paren_nested.cpp"),
        &[42],
    );
}

#[test]
#[ignore = "strict GCC nested braced array element, see D48"]
fn paren_array_binding() {
    Runner::new().compare_all(
        "parenthesized array containing a braced reference element",
        include_str!("../../tests/paren_nested_array.cpp"),
        &[42],
    );
}

#[path = "differential/dynamic_arrays.rs"]
mod dynamic_arrays;

checked_inputs!(
    dynamic_array_domain,
    dynamic_array_inputs,
    dynamic_array_generator,
    dynamic_arrays::SHAPES,
    "dynamic array"
);

#[test]
fn dynamic_arrays() {
    let runner = Runner::new();
    runner.compare_all(
        "postincrement before the scalar allocation",
        include_str!("../../examples/heap_prefix.cpp"),
        &[42],
    );
    runner.compare_all(
        "throwing value-initialized class suffix",
        include_str!("../../tests/heap_suffix_throw.cpp"),
        &[42],
    );
    runner.report(check(
        &config("dynamic_arrays", 64),
        dynamic_array_inputs(),
        |(kind, a, k, parens)| {
            let (source, expected) = dynamic_arrays::dynamic_arrays(kind, a, k, parens);
            let form = if parens { "parentheses" } else { "braces" };
            runner.compare_all(
                &format!("dynamic array {kind} with {form}"),
                &source,
                &[expected],
            );
        },
    ));
}

// A zero or negative bound and a prefix that does not fit bypass
// fail(). An exact fit reaches it. Never allocate the negative cases
// natively. The two strict runs below use zero bounds.
#[test]
fn array_bound_lean_only() {
    let runner = Runner::new();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bound.cpp");
    for n in [-1, 0, 1] {
        for (items, count) in [("fail()", 1), ("fail(),2", 2)] {
            for init in [format!("{{{items}}}"), format!("({items})")] {
                let source = format!(
                    "int fail(){{throw 7;}} int main(){{int n={n};
                     try{{int* p=new int[n]{init};delete[] p;}}
                     catch(int i){{return i;}}catch(...){{return 42;}}return 1;}}"
                );
                let expected = if n < count { 42 } else { 7 };
                fs::write(&path, &source).unwrap();
                for all in [false, true] {
                    let mut cmd = timed(&runner.lean);
                    cmd.env("CLANGXX", &runner.clang);
                    if all {
                        cmd.arg("--all");
                    }
                    let out = invoke(cmd.arg(&path));
                    let correct = if all {
                        exact_outcomes(&out.stdout, &[expected])
                    } else {
                        out.stdout == format!("ok {expected}\n").as_bytes()
                    };
                    assert!(out.status.success() && correct, "{source}\n{out:?}");
                }
            }
        }
    }
}

#[test]
#[ignore = "strict Clang short array bound before a throwing initializer, see D50"]
fn short_array_before_initializer() {
    Runner::new().compare_all(
        "short braced new[] bound",
        include_str!("../../tests/array_bound_throw.cpp"),
        &[42],
    );
}

#[test]
#[ignore = "strict Clang short parenthesized bound and rethrow, see D50"]
fn short_array_rethrow() {
    Runner::new().compare_all(
        "short parenthesized new[] bound",
        include_str!("../../tests/array_bound_rethrow.cpp"),
        &[42],
    );
}

#[test]
#[ignore = "strict GCC explicit default constructor for a value-initialized suffix, see D51"]
fn heap_explicit_default() {
    Runner::new().compare_all(
        "explicit default constructor",
        include_str!("../../tests/heap_explicit_default.cpp"),
        &[42],
    );
}

#[test]
#[ignore = "strict Clang omitted class row, see D52"]
fn heap_omitted_row() {
    Runner::new().compare_all(
        "every element in the omitted row is initialized",
        include_str!("../../tests/heap_omitted_row.cpp"),
        &[42],
    );
}

#[test]
#[ignore = "strict GCC duplicate cleanup after throwing in a heap row, see D21"]
fn heap_failed_row() {
    Runner::new().compare_all(
        "heap row cleanup on constructor failure",
        include_str!("../../tests/heap_failed_row.cpp"),
        &[42],
    );
}

#[path = "differential/rollback.rs"]
mod rollback;

#[test]
fn array_rollback_controls() {
    let runner = Runner::new();
    for (name, source, expected) in rollback::controls() {
        runner.compare_all(name, &source, &[expected]);
    }
    eprintln!("Lean exact outcome sets {}", runner.exact_sets.get());
    eprintln!("Lean rule hits {:?}", runner.hits.borrow());
    assert!(!runner.hits.borrow().is_empty());
}

// D54. Check both execution modes against the independent cleanup order.
// These cases stay outside compiler and rule coverage totals.
#[test]
fn array_rollback_lean_only() {
    let runner = Runner::new();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("rollback.cpp");
    let run = |args: &[&str]| {
        invoke(
            timed(&runner.lean)
                .env("CLANGXX", &runner.clang)
                .args(args)
                .arg(&path),
        )
    };
    let mut failures = Vec::new();
    for (i, (source, expected)) in rollback::lean_only().into_iter().enumerate() {
        fs::write(&path, &source).unwrap();
        let fixed = run(&[]);
        let all = run(&["--all", "--nodes", "500000", "--fuel", "2000"]);
        if !fixed.status.success()
            || fixed.stdout != format!("ok {expected}\n").as_bytes()
            || !all.status.success()
            || !exact_outcomes(&all.stdout, &[expected])
        {
            failures.push(format!(
                "case {i} expected {expected}\n{source}\n{fixed:?}\n{all:?}"
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{} array rollback cases failed\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
#[ignore = "strict array rollback and extended temporary cleanup order, see D54"]
fn array_rollback_order() {
    Runner::new().compare_all(
        "completed element before its extended referent",
        include_str!("../../tests/rollback_order.cpp"),
        &[42],
    );
}

#[path = "differential/reverse.rs"]
mod reverse;

#[ephyra::generator]
fn reverse_domain(case: &reverse::Case) -> bool {
    reverse::valid(case)
}

#[ephyra::generator(reverse_domain)]
fn reverse_inputs() -> impl Gen<Value = reverse::Case> {
    reverse::cases()
}

#[test]
fn reverse_generator() {
    check_generator(
        &config("reverse_generator", 4096),
        reverse_inputs(),
        reverse_domain,
    )
    .assert_passed();
    check_shrinker(
        &config("reverse_shrinker", 4096),
        reverse_inputs(),
        reverse_domain,
        reverse::weight,
    )
    .assert_passed();

    let sample = |seed| ephyra::Source::new(seed, 32).draw(&reverse_inputs());
    let mut sources = BTreeSet::new();
    let mut shapes = BTreeSet::new();
    for seed in 0..128 {
        let case = sample(seed);
        assert_eq!(case, sample(seed));
        sources.insert(reverse::source(&case, false));
        shapes.insert((case.3, case.4, case.1.len().min(2)));
    }
    assert!(sources.len() > 64);
    assert_eq!(shapes.len(), 12);
}

// Synthetic wrong postcondition. Keep distinct endpoints while reducing the
// input, then check the first mismatching cell on both original and minimum.
fn reverse_control(runner: &Runner) {
    let original = (2, vec![17, 42, 42, 6, -5], 1, false, false);
    let mut minimum = original.clone();
    while let Some(next) = reverse_inputs()
        .shrink_candidates(&minimum)
        .into_iter()
        .find(|c| c.1.first() != c.1.last())
    {
        assert!(reverse_domain(&next) && reverse::weight(&next) < reverse::weight(&minimum));
        minimum = next;
    }
    assert_eq!((minimum.0, minimum.1.len(), minimum.2), (0, 2, 0));
    for case in [&original, &minimum] {
        let positive = reverse::source(case, false);
        let wrong = reverse::source(case, true);
        if case == &minimum {
            runner.compare_all("reverse minimum", &positive, &[0]);
            runner.compare_all("reverse identity control", &wrong, &[1]);
        } else {
            runner.compare_bounded_singleton("reverse original", &positive, 0);
            runner.compare_bounded_singleton("reverse identity control", &wrong, case.0 + 1);
        }
    }
    eprintln!("Synthetic identity reduction {original:?} -> {minimum:?}");
}

#[test]
fn reverse_slices() {
    let runner = Runner::new();
    for case in [
        (1, vec![], 0, false, true),
        (0, vec![], 0, true, false),
        (0, vec![i32::MIN], 1, false, false),
        (1, vec![8, -7], 1, false, false),
    ] {
        runner.compare_all("reverse small", &reverse::source(&case, false), &[0]);
    }
    for case in [
        (1, vec![i32::MAX, 0, i32::MIN], 2, true, true),
        (2, vec![1, -1, 0, 0, 2, -1], 1, false, true),
    ] {
        runner.compare_bounded_singleton("reverse twice", &reverse::source(&case, false), 0);
    }
    reverse_control(&runner);
    let mut sources = BTreeSet::new();
    let mut shapes = BTreeSet::new();
    let report = check(&config("reverse_slices", 32), reverse_inputs(), |case| {
        let source = reverse::source(&case, false);
        let family = match (case.3, case.4) {
            (false, false) => "reverse automatic",
            (false, true) => "reverse automatic twice",
            (true, false) => "reverse dynamic",
            (true, true) => "reverse dynamic twice",
        };
        runner.compare_bounded_singleton(family, &source, 0);
        sources.insert(source);
        shapes.insert(reverse::shape(&case));
    });
    eprintln!(
        "Reverse draws: {} distinct sources, {} storage/call/extent combinations",
        sources.len(),
        shapes.len()
    );
    runner.report(report);
}

#[path = "differential/queue.rs"]
mod queue;

#[ephyra::generator]
fn queue_domain(case: &queue::Case) -> bool {
    queue::valid(case)
}

#[ephyra::generator(queue_domain)]
fn queue_inputs() -> impl Gen<Value = queue::Case> {
    queue::cases()
}

#[test]
fn queue_generator() {
    check_generator(
        &config("queue_generator", 4096),
        queue_inputs(),
        queue_domain,
    )
    .assert_passed();
    check_shrinker(
        &config("queue_shrinker", 4096),
        queue_inputs(),
        queue_domain,
        queue::weight,
    )
    .assert_passed();

    let sample = |seed| ephyra::Source::new(seed, 32).draw(&queue_inputs());
    let mut sources = BTreeSet::new();
    let mut shapes = BTreeSet::new();
    for seed in 0..128 {
        let case = sample(seed);
        assert_eq!(case, sample(seed));
        sources.insert(queue::source(&case));
        shapes.insert(queue::shape(&case));
    }
    assert!(sources.len() > 64 && shapes.len() > 64);
}

#[test]
fn queue_traces() {
    let runner = Runner::new().with_header("../examples/library/queue.hpp");
    for source in queue::SMALL {
        runner.compare_all("small queues", source, &[0]);
    }
    runner.compare_all("full queue", &queue::full(false), &[0]);
    runner.compare_all("full queue acceptance control", &queue::full(true), &[2]);
    for boundary in queue::boundaries() {
        runner.compare_singleton_with_fuel("queue boundary", &queue::source(&boundary), 0, 100_000);
    }

    let mut sources = BTreeSet::new();
    let mut shapes = BTreeSet::new();
    let mut prefixes = 0;
    let report = check(&config("queue_traces", 24), queue_inputs(), |case| {
        let source = queue::source(&case);
        runner.compare_singleton_with_fuel("disjoint queues", &source, 0, 100_000);
        sources.insert(source);
        shapes.insert(queue::shape(&case));
        prefixes += case.4.len();
    });
    eprintln!(
        "Queue draws: {} distinct sources, {} operation shapes, {prefixes} prefixes",
        sources.len(),
        shapes.len()
    );
    runner.report(report);
}

#[path = "differential/ring.rs"]
mod ring;

#[ephyra::generator(ring::valid)]
fn ring_inputs() -> impl Gen<Value = ring::Case> {
    ring::cases()
}

#[test]
fn ring_generator() {
    check_generator(&config("ring_generator", 4096), ring_inputs(), ring::valid).assert_passed();
    check_shrinker(
        &config("ring_shrinker", 4096),
        ring_inputs(),
        ring::valid,
        ring::weight,
    )
    .assert_passed();
    let sample = |seed| ephyra::Source::new(seed, 32).draw(&ring_inputs());
    let mut sources = BTreeSet::new();
    let mut shapes = BTreeSet::new();
    for seed in 0..128 {
        let case = sample(seed);
        assert_eq!(case, sample(seed));
        sources.insert(ring::source(&case));
        shapes.insert(ring::shape(&case));
    }
    assert!(sources.len() > 64 && shapes.len() > 32);
}

#[test]
fn ring_traces() {
    let runner = Runner::new()
        .with_header("../third_party/ring-span-lite/include/nonstd/ring_span.hpp")
        .with_include("../third_party/ring-span-lite/include")
        .with_selector("../examples/library/ring_selection.cpp");
    // Preserve the ordinary depth-first controls and account separately for
    // the complete breadth-first comparisons over all generated clients.
    let coalesced = Cell::new(0);
    let exact = |source: &str, expected: u8| {
        runner.coalesced_exact("ring", source, expected);
        coalesced.set(coalesced.get() + 1);
    };
    runner.compare_all("empty ring", ring::EMPTY, &[0]);
    exact(ring::EMPTY, 0);
    runner.compare("full ring", &ring::full(false), &[0]);
    exact(&ring::full(false), 0);
    runner.compare("full ring rejection control", &ring::full(true), &[1]);
    exact(&ring::full(true), 1);
    for case in ring::boundaries() {
        let source = ring::source(&case);
        runner.compare_singleton_with_fuel("ring boundary", &source, 0, 100_000);
        exact(&source, 0);
    }
    let mut sources = BTreeSet::new();
    let mut shapes = BTreeSet::new();
    let mut prefixes = 0;
    let report = check(&config("ring_traces", 8), ring_inputs(), |case| {
        let source = ring::source(&case);
        runner.compare("overwriting ring", &source, &[0]);
        exact(&source, 0);
        sources.insert(source);
        shapes.insert(ring::shape(&case));
        prefixes += case.1.len() + 1;
    });
    eprintln!("Lean coalesced exact sets {}", coalesced.get());
    eprintln!(
        "Ring draws: {} distinct sources, {} shapes, {prefixes} prefixes",
        sources.len(),
        shapes.len()
    );
    runner.report(report);
}

#[path = "differential/ref_array.rs"]
mod ref_array;

fn ref_array_domain(case: &ref_array::Case) -> bool {
    ref_array::valid(case)
}

#[ephyra::generator(ref_array_domain)]
fn ref_array_inputs() -> impl Gen<Value = ref_array::Case> {
    ref_array::cases()
}

#[test]
fn ref_array_generator() {
    check_generator(
        &config("ref_array_generator", 4096),
        ref_array_inputs(),
        ref_array_domain,
    )
    .assert_passed();
    check_shrinker(
        &config("ref_array_shrinker", 4096),
        ref_array_inputs(),
        ref_array_domain,
        ref_array::weight,
    )
    .assert_passed();
    let sample = |seed| ephyra::Source::new(seed, 32).draw(&ref_array_inputs());
    let mut sources = BTreeSet::new();
    let mut shapes = BTreeSet::new();
    for seed in 0..128 {
        let case = sample(seed);
        assert_eq!(case, sample(seed));
        let (source, expected) = ref_array::render(&case);
        let (tracked, n, ids, count, index) = ref_array::shape(&case);
        let old = if count % 2 == 0 || index > 0 && index + 1 < n {
            index
        } else {
            n - 1 - index
        };
        assert_eq!(
            expected,
            [case.2.0, case.2.1][usize::from((ids >> old) & 1)]
        );
        sources.insert(source);
        shapes.insert((tracked, n, count));
    }
    assert!(sources.len() > 96);
    assert_eq!(shapes.len(), 16);
}

#[test]
fn ref_array_exchange() {
    let runner = Runner::new().with_header("../examples/library/ref_array_instances.hpp");
    let coalesced = Cell::new(0);
    let compare = |case: &ref_array::Case| {
        let (source, answer) = ref_array::render(case);
        runner.compare("reference array", &source, &[answer]);
        runner.coalesced_exact("reference array", &source, answer);
        coalesced.set(coalesced.get() + 1);
    };
    for case in ref_array::boundaries() {
        compare(&case);
    }
    let report = check(
        &config("ref_array_exchange", 12),
        ref_array_inputs(),
        |case| {
            compare(&case);
        },
    );
    eprintln!("Lean coalesced exact sets {}", coalesced.get());
    runner.report(report);
}

#[path = "differential/search.rs"]
mod search;

fn search_domain(case: &search::Case) -> bool {
    search::valid(case)
}

#[ephyra::generator(search_domain)]
fn search_inputs() -> impl Gen<Value = search::Case> {
    search::cases()
}

#[test]
fn search_generator() {
    check_generator(
        &config("search_generator", 4096),
        search_inputs(),
        search_domain,
    )
    .assert_passed();
    check_shrinker(
        &config("search_shrinker", 4096),
        search_inputs(),
        search_domain,
        search::weight,
    )
    .assert_passed();
    let sample = |seed| ephyra::Source::new(seed, 32).draw(&search_inputs());
    let mut sources = BTreeSet::new();
    let mut shapes = BTreeSet::new();
    let mut walks = BTreeSet::new();
    for seed in 0..128 {
        let case = sample(seed);
        assert_eq!(case, sample(seed));
        let (_, _, first, last) = search::shape(&case);
        let (trace, at) = search::trace(&case);
        assert!((first..=last).contains(&at));
        assert_eq!(trace.matches("++it;").count(), usize::from(at - first));
        walks.insert((at == last, at > first));
        sources.insert(search::source(&case, "cursor_index"));
        shapes.insert(search::shape(&case));
    }
    assert!(sources.len() > 64 && shapes.len() > 24);
    assert_eq!(walks.len(), 4);
}

fn linked_search(name: &str, method: &str) {
    let runner = Runner::new()
        .with_header("../examples/library/search.hpp")
        .with_selector("../examples/library/search_selection.cpp");
    let compare = |case: &search::Case| {
        let expected = [search::expected(case)];
        let source = search::source(case, method);
        runner.compare(method, &source, &expected);
        let result = runner.explore_with_limits(&source, 4_000_000, 2_000);
        runner.require_complete(method, &source, &expected, result);
    };
    for case in search::boundaries() {
        assert!(search::valid(&case));
        compare(&case);
    }
    let mut sources = BTreeSet::new();
    let mut shapes = BTreeSet::new();
    let report = check(&config(name, 24), search_inputs(), |case| {
        compare(&case);
        sources.insert(search::source(&case, method));
        shapes.insert(search::shape(&case));
    });
    eprintln!(
        "Search draws: {} distinct clients, {} specialization and range shapes",
        sources.len(),
        shapes.len()
    );
    runner.report(report);
}

#[test]
fn cursor_trace() {
    let runner = Runner::new()
        .with_header("../examples/library/search.hpp")
        .with_selector("../examples/library/search_selection.cpp");
    let compare = |case: &search::Case| {
        let (source, position) = search::trace(case);
        runner.compare("cursor_trace", &source, &[position]);
        let result = runner.explore_with_limits(&source, 4_000_000, 2_000);
        runner.require_complete("cursor_trace", &source, &[position], result);
    };
    for case in search::boundaries() {
        compare(&case);
    }
    let report = check(&config("cursor_trace", 24), search_inputs(), |case| {
        compare(&case);
    });
    runner.report(report);
}

#[test]
fn cursor_search() {
    linked_search("cursor_search", "cursor_index");
}

#[test]
fn pointer_search() {
    linked_search("pointer_search", "pointer_index");
}

#[path = "differential/allocation.rs"]
mod allocation;

#[ephyra::generator]
fn dynamic_domain(case: &allocation::Case) -> bool {
    allocation::valid(case)
}

#[ephyra::generator(dynamic_domain)]
fn dynamic_inputs() -> impl Gen<Value = allocation::Case> {
    allocation::cases()
}

#[test]
fn dynamic_generator() {
    check_generator(
        &config("dynamic_generator", 4096),
        dynamic_inputs(),
        dynamic_domain,
    )
    .assert_passed();
    check_shrinker(
        &config("dynamic_shrinker", 4096),
        dynamic_inputs(),
        dynamic_domain,
        allocation::weight,
    )
    .assert_passed();
    let mut sources = BTreeSet::new();
    let mut layouts = BTreeSet::new();
    let sample = |seed| ephyra::Source::new(seed, 32).draw(&dynamic_inputs());
    for seed in 0..128 {
        let case = sample(seed);
        assert_eq!(case, sample(seed));
        let (source, word) = allocation::dynamic(&case);
        sources.insert(source);
        layouts.insert((case.3, case.4));
        assert_eq!(word.len(), 7);
    }
    assert!(sources.len() > 64);
    assert_eq!(layouts.len(), 12);
}

#[test]
fn allocation_projection_controls() {
    use allocation::{Event::*, Kind::*, parse};
    let acquired = "allocation acquire 19 array 0\n";
    let released = "allocation release 19 array 0\n";
    let end = "allocation boundary 0\n";
    assert_eq!(
        parse(&format!("{acquired}{released}{end}")),
        Some(vec![
            Acquire(0, Array(0)),
            Release(0, Array(0)),
            Boundary(0)
        ])
    );
    assert_eq!(
        parse(&format!("{acquired}allocation boundary 1\n")),
        Some(vec![Acquire(0, Array(0)), Boundary(1)])
    );
    for word in [
        format!("{acquired}{end}"),
        format!("{acquired}{released}"),
        format!("{acquired}{released}{released}{end}"),
        format!("{acquired}{released}{acquired}{released}{end}"),
        format!("{acquired}allocation release 19 single 1\n{end}"),
        format!("{end}{acquired}"),
    ] {
        assert!(parse(&word).is_none(), "{word}");
    }
}

impl Runner {
    fn check_allocations(&self, source: &str, expected: &[allocation::Event]) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.cpp");
        fs::write(&path, source).unwrap();
        let mut command = timed(&self.lean);
        command.env("CLANGXX", &self.clang).arg("--allocations");
        self.link(&mut command, None);
        let run = invoke(command.arg(path));
        assert!(
            run.status.success() && run.stdout == b"ok 0\n",
            "{source}\n{run:?}"
        );
        let events = String::from_utf8(run.stderr).unwrap();
        if allocation::parse(&events).as_deref() != Some(expected) {
            ephyra::signature("dynamic storage history");
            panic!("{source}\nexpected {expected:?}\nobserved {events}");
        }
    }
}

#[test]
fn dynamic_inventory() {
    let runner = Runner::new();
    for case in [
        (0, vec![], 0, 0, false),
        (1, vec![], 0, 5, true),
        (1, vec![1, 0], 1, 3, false),
    ] {
        let (source, events) = allocation::dynamic(&case);
        runner.compare_all("dynamic boundary", &source, &[0]);
        runner.check_allocations(&source, &events);
    }
    let mut layouts = BTreeSet::new();
    let report = check(&config("dynamic_inventory", 24), dynamic_inputs(), |case| {
        let (source, events) = allocation::dynamic(&case);
        runner.compare_bounded_singleton("dynamic inventory", &source, 0);
        runner.check_allocations(&source, &events);
        layouts.insert((case.3, case.4));
    });
    eprintln!(
        "Dynamic release-order and call combinations: {}",
        layouts.len()
    );
    runner.report(report);
}

#[path = "differential/unique.rs"]
mod unique;

#[ephyra::generator]
fn unique_domain(case: &unique::Case) -> bool {
    unique::valid(case)
}

#[ephyra::generator(unique_domain)]
fn unique_inputs() -> impl Gen<Value = unique::Case> {
    unique::cases()
}

#[test]
fn unique_generator() {
    check_generator(
        &config("unique_generator", 4096),
        unique_inputs(),
        unique_domain,
    )
    .assert_passed();
    check_shrinker(
        &config("unique_shrinker", 4096),
        unique_inputs(),
        unique_domain,
        unique::weight,
    )
    .assert_passed();
    let sample = |seed| ephyra::Source::new(seed, 32).draw(&unique_inputs());
    let mut shapes = BTreeSet::new();
    let mut actions = BTreeSet::new();
    for seed in 0..256 {
        let case = sample(seed);
        assert_eq!(case, sample(seed));
        assert_eq!(unique::render(&case), unique::render(&case));
        for &op in &case.2 {
            actions.insert((case.1, op));
        }
        shapes.insert((case.1, case.2));
    }
    assert!(shapes.len() > 128);
    assert_eq!(actions.len(), 28);
}

#[test]
fn unique_transfers() {
    let runner = Runner::new().with_header("../examples/library/unique_int.hpp");
    for case in [
        (42, false, vec![(false, 2)]),
        (10, true, vec![(false, 4), (false, 0), (false, 3)]),
        (20, true, vec![(false, 1), (true, 4)]),
        (30, false, vec![(true, 6), (true, 5)]),
    ] {
        let (source, events) = unique::render(&case);
        // The three-action boundary also checks both owners after each call.
        // Complete the search even when the usual 500k nodes are insufficient.
        runner.compare("unique boundary", &source, &[0]);
        runner.require_complete(
            "unique boundary",
            &source,
            &[0],
            runner.explore_with_limits(&source, 8_000_000, 3_000),
        );
        runner.check_allocations(&source, &events);
    }
    let mut actions = BTreeSet::new();
    let report = check(&config("unique_transfers", 24), unique_inputs(), |case| {
        let (source, events) = unique::render(&case);
        runner.compare_bounded_singleton("unique ownership", &source, 0);
        runner.check_allocations(&source, &events);
        for &op in &case.2 {
            actions.insert((case.1, op));
        }
    });
    eprintln!(
        "Unique exit, destination and action combinations: {}",
        actions.len()
    );
    runner.report(report);
}

#[path = "differential/list.rs"]
mod list;

#[ephyra::generator]
fn list_domain(case: &list::Case) -> bool {
    list::valid(case)
}

#[ephyra::generator(list_domain)]
fn list_inputs() -> impl Gen<Value = list::Case> {
    list::cases()
}

#[test]
fn list_generator() {
    check_generator(&config("list_generator", 4096), list_inputs(), list_domain).assert_passed();
    check_shrinker(
        &config("list_shrinker", 4096),
        list_inputs(),
        list_domain,
        list::weight,
    )
    .assert_passed();
    let sample = |seed| ephyra::Source::new(seed, 32).draw(&list_inputs());
    let mut shapes = BTreeSet::new();
    let mut actions = BTreeSet::new();
    for seed in 0..256 {
        let case = sample(seed);
        assert_eq!(case, sample(seed));
        assert_eq!(list::render(&case, true), list::render(&case, true));
        actions.extend(case.1.iter().copied());
        shapes.insert(case.1);
    }
    assert!(shapes.len() > 128);
    assert_eq!(actions.len(), 10);
}

#[test]
fn list_traces() {
    let runner = Runner::new().with_header("../examples/library/int_list.hpp");
    for case in [
        (42, vec![(false, 0)]),
        (7, vec![(true, 2)]),
        (8, vec![(true, 3)]),
        (9, vec![(false, 4)]),
    ] {
        let (source, events) = list::render(&case, true);
        runner.compare_bounded_singleton("list boundary", &source, 0);
        runner.check_allocations(&source, &events);
        // Isolate the prefix checks from the early-return repetition so
        // exhaustive search covers complete empty and nonempty retries.
        let (source, events) = list::render(&case, false);
        runner.compare_all("list prefix", &source, &[0]);
        runner.check_allocations(&source, &events);
    }
    let compare = |case| {
        let (source, events) = list::render(&case, true);
        runner.compare_singleton_with_fuel("list trace", &source, 0, 50_000);
        runner.check_allocations(&source, &events);
    };
    compare((
        7,
        vec![
            (false, 0),
            (false, 0),
            (true, 1),
            (false, 3),
            (false, 2),
            (true, 3),
        ],
    ));
    compare((
        9,
        vec![
            (true, 0),
            (true, 1),
            (true, 4),
            (true, 4),
            (true, 0),
            (true, 2),
        ],
    ));
    let report = check(&config("list_traces", 24), list_inputs(), compare);
    runner.report(report);
}

#[path = "differential/mini.rs"]
mod mini;

#[ephyra::generator]
fn mini_domain(case: &mini::Case) -> bool {
    mini::valid(case)
}

#[ephyra::generator(mini_domain)]
fn mini_inputs() -> impl Gen<Value = mini::Case> {
    mini::cases()
}

#[test]
fn mini_generator() {
    check_generator(&config("mini_generator", 4096), mini_inputs(), mini_domain).assert_passed();
    check_shrinker(
        &config("mini_shrinker", 4096),
        mini_inputs(),
        mini_domain,
        mini::weight,
    )
    .assert_passed();
    let sample = |seed| ephyra::Source::new(seed, 32).draw(&mini_inputs());
    let mut shapes = BTreeSet::new();
    let mut actions = BTreeSet::new();
    for seed in 0..256 {
        let case = sample(seed);
        assert_eq!(case, sample(seed));
        assert_eq!(mini::render(&case), mini::render(&case));
        actions.extend(case.2.iter().copied());
        shapes.insert(case.2);
    }
    assert!(shapes.len() > 128);
    assert_eq!(actions.len(), 70);
}

#[test]
fn mini_growth() {
    let runner = Runner::new().with_header("../examples/library/mini_vector.hpp");
    for body in [
        "return v.size() + v.capacity();",
        "try { p.allocations = 0; v.reserve(1); } catch (int code) { return code - 71; } return 1;",
        "try { v.reserve(1048577); } catch (int code) { return code - 73; } return 1;",
        "Tracked x(11,p); Tracked y(static_cast<Tracked&&>(x)); return y.value + x.value - 11;",
        "GrowthPlan q; Tracked x(3,q); try { v.push_back(x); } catch (int code) { return code - 74 + v.size(); } return 1;",
        "p.destroyed = 2147483647; { Tracked x(0,p); } return p.destroyed - 2147483647;",
    ] {
        let source = format!(
            "#include \"mini_vector.hpp\"\nint main() {{ GrowthPlan p; MiniVector v(p); {body} }}\n"
        );
        runner.compare_all("mini boundary", &source, &[0]);
        runner.check_allocations(&source, &[allocation::Event::Boundary(0)]);
    }
    let compare = |case| {
        let (source, events) = mini::render(&case);
        runner.compare_singleton_with_fuel("mini growth", &source, 0, 100_000);
        runner.check_allocations(&source, &events);
    };
    for fault in 0..=6 {
        compare((3, 5, vec![(1, fault)]));
        compare((2, -11, vec![(6, 0), (9, fault), (1, 0)]));
    }
    compare((2, -2, vec![(4, 5), (7, 0), (2, 1), (4, 1)]));
    compare((0, 4, vec![(0, 1), (7, 4), (7, 3), (8, 0)]));
    compare((3, 7, vec![(3, 2), (6, 0), (5, 0), (0, 6)]));
    let report = check(&config("mini_growth", 24), mini_inputs(), compare);
    runner.report(report);
}

#[path = "differential/tracked.rs"]
mod tracked;

#[ephyra::generator]
fn tracked_domain(case: &tracked::Case) -> bool {
    tracked::valid(case)
}

#[ephyra::generator(tracked_domain)]
fn tracked_inputs() -> impl Gen<Value = tracked::Case> {
    tracked::cases()
}

#[test]
fn tracked_generator() {
    check_generator(
        &config("tracked_generator", 4096),
        tracked_inputs(),
        tracked_domain,
    )
    .assert_passed();
    check_shrinker(
        &config("tracked_shrinker", 4096),
        tracked_inputs(),
        tracked_domain,
        tracked::weight,
    )
    .assert_passed();
    let sample = |seed| ephyra::Source::new(seed, 32).draw(&tracked_inputs());
    let mut shapes = BTreeSet::new();
    let mut actions = BTreeSet::new();
    for seed in 0..256 {
        let case = sample(seed);
        assert_eq!(case, sample(seed));
        assert_eq!(tracked::render(&case), tracked::render(&sample(seed)));
        actions.extend(case.3.iter().copied());
        shapes.insert((case.2, case.3));
    }
    assert!(shapes.len() > 128);
    assert_eq!(actions.len(), 9);
}

#[test]
fn tracked_moves() {
    let runner = Runner::new().with_header("../examples/library/mini_vector.hpp");
    let coalesced = Cell::new(0);
    let compare = |case| {
        let (source, events) = tracked::render(&case);
        runner.compare("tracked moves", &source, &[0]);
        runner.coalesced_exact("tracked moves", &source, 0);
        runner.check_allocations(&source, &events);
        coalesced.set(coalesced.get() + 1);
    };
    compare((-128, 127, false, vec![(0, 0), (1, 1), (2, 2)]));
    compare((0, 0, true, vec![(1, 2)]));
    compare((11, 11, false, vec![(2, 1), (0, 2), (1, 0)]));
    compare((-123, 7, true, vec![(0, 1), (2, 0), (2, 2), (1, 2), (0, 1)]));
    let report = check(&config("tracked_moves", 16), tracked_inputs(), compare);
    eprintln!("Lean coalesced exact sets {}", coalesced.get());
    runner.report(report);
}

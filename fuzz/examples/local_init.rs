//! Manual proof of one generated local_initialization outcome set. See docs/LocalInit.md.
use std::{env, fs, os::unix::fs::symlink, path::Path, process::Command};

#[allow(dead_code)]
#[path = "../tests/differential/local_init.rs"]
mod local_init;
#[allow(dead_code)]
#[path = "../tests/differential/trace_check.rs"]
mod trace_check;

fn main() {
    let [kind, a, k, flag]: [String; 4] = env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .expect("expected KIND A K FLAG");
    let (kind, a, k) = (
        kind.parse().unwrap(),
        a.parse().unwrap(),
        k.parse().unwrap(),
    );
    assert!(matches!(kind, 4 | 7 | 15) && a <= 63 && k <= 8);
    let (cpp, z) = local_init::local_init(kind, a, k, flag.parse().unwrap());
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let dir = tempfile::Builder::new()
        .prefix("theseus-local-init-")
        .tempdir()
        .unwrap()
        .keep();
    println!("{}", dir.display());
    for path in [
        ".lake",
        "scripts",
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
    ] {
        symlink(root.join(path), dir.join(path)).unwrap();
    }

    // Keep source locations stable across runs. The importer checks the fresh
    // normalized term twice and typechecks the equality in Lean.
    fs::write(dir.join("case.cpp"), cpp).unwrap();
    let checked = |cmd: &mut Command| {
        assert!(cmd.current_dir(&dir).status().unwrap().success(), "{cmd:?}");
    };
    checked(Command::new("python3").args([
        "scripts/logic_import.py",
        "case.cpp",
        "Program.lean",
        "--name",
        "sample",
        "--write",
    ]));
    let program = fs::read_to_string(dir.join("Program.lean")).unwrap();
    let proof = format!(
        r#"import LocalInit
{program}
open Theseus LocalInit
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false

def chunks := plan sample 3000 0 (initial sample)

theorem result (o : Outcome) : OutcomeOf sample o ↔ o = .normal {z} :=
  exact_outcomes sample {z} chunks (by join_eq) o

#print axioms result
"#
    );
    fs::write(dir.join("Check.lean"), proof).unwrap();
    fs::write(
        dir.join("LocalInit.lean"),
        include_str!("../LocalInit.lean"),
    )
    .unwrap();
    for name in ["LocalInit", "Check"] {
        checked(Command::new("lake").env("LEAN_PATH", &dir).args([
            "env",
            "lean",
            "-j1",
            "-s65536",
            "-o",
            &format!("{name}.olean"),
            &format!("{name}.lean"),
        ]));
    }
    println!("complete singleton {{{z}}}");
}

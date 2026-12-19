//! Shared native execution for reviewed, defined, byte-valued C++ programs.
use std::env;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

pub(crate) fn clang() -> String {
    env::var("CLANGXX").unwrap_or_else(|_| {
        std::iter::once("clang++".to_owned())
            .chain((14..=30).rev().map(|v| format!("clang++-{v}")))
            .find(|exe| {
                Command::new(exe)
                    .arg("--version")
                    .output()
                    .is_ok_and(|o| o.status.success())
            })
            .expect("set CLANGXX to a working clang++")
    })
}

pub(crate) fn timed(exe: impl AsRef<Path>) -> Command {
    let mut c = Command::new("timeout");
    c.args(["--verbose", "-k", "2s", "20s"]).arg(exe.as_ref());
    c
}

pub(crate) fn invoke(command: &mut Command) -> Output {
    command
        .output()
        .unwrap_or_else(|e| panic!("{command:?}: {e}"))
}

pub(crate) fn native(
    compiler: &str,
    opt: &str,
    extra: &[&str],
    source: &Path,
    binary: PathBuf,
) -> Result<u8, String> {
    let build = invoke(
        timed(compiler)
            .args(["-std=c++20", opt])
            .args(extra)
            .arg(source)
            .arg("-o")
            .arg(&binary),
    );
    if !build.status.success() {
        return Err(format!(
            "compile {} {}",
            build.status,
            String::from_utf8_lossy(&build.stderr)
        ));
    }
    native_exit(binary)
}

pub(crate) fn native_exit(binary: PathBuf) -> Result<u8, String> {
    let run = invoke(&mut timed(binary));
    // A normal return of 124 is legal. GNU timeout --verbose writes to stderr on expiry.
    if !run.stderr.is_empty() || !run.stdout.is_empty() || run.status.code().is_none() {
        return Err(format!("run {run:?}"));
    }
    u8::try_from(run.status.code().unwrap()).map_err(|_| format!("invalid exit status {run:?}"))
}

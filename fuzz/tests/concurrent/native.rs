//! All generated observations are isolated by position and read after both
//! joins. A single SC stamp counter imposes a total order on the markers.
use super::{Case, drivers, oracle, valid};
use std::fmt::Write;
use std::path::Path;
use std::{fs, thread};

pub fn source(case: &Case) -> String {
    assert!(valid(case));
    let mut cpp = String::from(
        r#"#include "queue.hpp"
#include <atomic>
#include <cstdio>
#include <mutex>
#include <thread>
struct Guard {
  std::mutex& m;
  explicit Guard(std::mutex& mu) : m(mu) { m.lock(); }
  ~Guard() { m.unlock(); }
};
bool push(IntQueue& q, std::mutex& m, int value) {
  Guard lock(m);
  return q.try_push(value);
}
bool pop(IntQueue& q, std::mutex& m, int& out) {
  Guard lock(m);
  return q.try_pop(out);
}
struct Stamp { int tid, ok, out; };
int main() {
  std::atomic<int> clock{0};
  std::mutex m;
"#,
    );
    let cap = case.0;
    let total = 2 * (case.1.len() + case.2.len());
    writeln!(cpp, "  Stamp stamps[{total}] = {{}};").unwrap();
    writeln!(cpp, "  int a[{cap}] = {{}}; IntQueue q(a, {cap});").unwrap();
    for (tid, script) in [&case.1, &case.2].iter().enumerate() {
        writeln!(cpp, "  std::thread t{tid}([&] {{").unwrap();
        writeln!(cpp, "    int out = 123; bool ok;").unwrap();
        for &arg in script.iter() {
            writeln!(cpp, "    stamps[clock.fetch_add(1)] = {{{tid}, -1, 0}};").unwrap();
            if arg == 0 {
                writeln!(cpp, "    ok = pop(q, m, out);").unwrap();
            } else {
                writeln!(cpp, "    ok = push(q, m, {arg});").unwrap();
            }
            writeln!(cpp, "    stamps[clock.fetch_add(1)] = {{{tid}, ok, out}};").unwrap();
        }
        writeln!(cpp, "  }});").unwrap();
    }
    cpp.push_str(
        r#"  t0.join(); t1.join();
  for (Stamp s : stamps) {
    if (s.ok == -1) std::printf("c%d ", s.tid);
    else std::printf("r%d:%d:%d ", s.tid, s.ok, s.out);
  }
  std::printf("s:%d\n", q.size());
}
"#,
    );
    cpp
}

pub fn compare(case: &Case, gcc: &str, clang: &str) -> String {
    let cpp = source(case);
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("workers.cpp");
    fs::write(&path, &cpp).unwrap();
    let header = Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples/library");
    let variants = [(gcc, "-O0"), (gcc, "-O2"), (clang, "-O0"), (clang, "-O2")];
    thread::scope(|scope| {
        let jobs: Vec<_> = variants
            .iter()
            .enumerate()
            .map(|(i, (compiler, opt))| {
                let binary = dir.path().join(format!("workers{i}"));
                let mut build = drivers::timed(compiler);
                build
                    .args(["-std=c++20", "-pthread", opt, "-I"])
                    .arg(&header)
                    .arg(&path)
                    .arg("-o")
                    .arg(&binary);
                scope.spawn(move || {
                    let compiled = drivers::invoke(&mut build);
                    if !compiled.status.success() {
                        return Err(format!("compile {compiled:?}"));
                    }
                    let run = drivers::invoke(&mut drivers::timed(binary));
                    if !run.status.success() || !run.stderr.is_empty() {
                        return Err(format!("run {run:?}"));
                    }
                    let text = std::str::from_utf8(&run.stdout)
                        .ok()
                        .and_then(|s| s.strip_suffix('\n'));
                    let Some(log) = text.and_then(oracle::parse) else {
                        return Err(format!("malformed observation {run:?}"));
                    };
                    if !oracle::accepts(case, &log, true, None) {
                        return Err(format!("excluded observation {text:?}"));
                    }
                    Ok(())
                })
            })
            .collect();
        for ((compiler, opt), job) in variants.into_iter().zip(jobs) {
            if let Err(reason) = job.join().unwrap() {
                ephyra::signature(format!(
                    "FIFO native {compiler} {opt} {}",
                    reason.split_whitespace().next().unwrap()
                ));
                panic!("{compiler} -std=c++20 -pthread {opt} {reason}\n{cpp}");
            }
        }
    });
    cpp
}

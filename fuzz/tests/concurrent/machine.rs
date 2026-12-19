//! Line protocol for the executable scheduler. Keep machine coverage
//! explicitly separate from the Rust model and native measurements.
use super::oracle::{self, Log};
use super::{Case, drivers};
use std::{collections::BTreeSet, path::PathBuf};

pub struct Machine(Option<PathBuf>);

impl Machine {
    pub fn new() -> Self {
        let path = std::env::var_os("THESEUS_FIFO").map(PathBuf::from);
        if let Some(exe) = &path {
            eprintln!("Concurrent Lean FIFO executable {exe:?}");
            assert!(exe.is_file());
        } else {
            eprintln!("THESEUS_FIFO unset. No Lean machine comparisons.");
        }
        Self(path)
    }

    fn invoke(&self, case: &Case, choices: &str) -> String {
        let digits = |ops: &[u8]| ops.iter().map(|v| char::from(b'0' + v)).collect::<String>();
        let args = [
            case.0.to_string(),
            digits(&case.1),
            digits(&case.2),
            choices.to_owned(),
        ];
        let output = drivers::invoke(drivers::timed(self.0.as_ref().unwrap()).args(&args));
        assert!(
            output.status.success() && output.stderr.is_empty(),
            "FIFO machine {args:?}: {output:?}"
        );
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.ends_with('\n'), "missing final newline {text:?}");
        text
    }

    pub fn scheduled(&self, case: &Case, choices: &[usize], expected: &Log) {
        if self.0.is_none() {
            return;
        }
        let picks: String = choices
            .iter()
            .map(|t| if *t == 0 { '0' } else { '1' })
            .collect();
        let output = self.invoke(case, &picks);
        let got =
            oracle::parse(output.strip_suffix('\n').unwrap()).expect("malformed machine result");
        if &got != expected || !oracle::accepts(case, &got, true, None) {
            ephyra::signature("FIFO scheduled comparison");
            panic!("case {case:?}, picks {picks}, expected {expected:?}, got {got:?}");
        }
    }

    pub fn all(&self, case: &Case, expected: &BTreeSet<Log>) {
        if self.0.is_none() {
            return;
        }
        let output = self.invoke(case, "all");
        let mut lines = output.lines();
        assert_eq!(
            lines.next(),
            Some("complete"),
            "FIFO cutoff or missing header {case:?} {output}"
        );
        let mut observed = BTreeSet::new();
        for line in lines {
            let log = oracle::parse(line).expect("malformed exhaustive result");
            assert!(
                oracle::accepts(case, &log, true, None),
                "{case:?} excluded {line:?}"
            );
            assert!(observed.insert(log), "duplicate result {line:?}");
        }
        assert_eq!(&observed, expected, "complete Lean histories {case:?}");
    }
}

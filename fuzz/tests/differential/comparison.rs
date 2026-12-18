// The native oracle and the bounded model are independent. This diagnostic
// has no effect on whether a property fails or how the failure is shrunk.
use std::collections::BTreeSet;

#[derive(Default)]
pub struct Evidence {
    exits: BTreeSet<u8>,
    fixed_witness: Option<u8>,
    barrier: Option<&'static str>,
}

impl Evidence {
    pub fn unavailable(reason: &'static str) -> Self {
        Self {
            barrier: Some(reason),
            ..Self::default()
        }
    }

    pub fn parse(status: Option<i32>, stdout: &[u8], fixed: Option<u8>) -> Self {
        let invalid = || Self::unavailable("malformed search report");
        let Ok(text) = std::str::from_utf8(stdout) else {
            return invalid();
        };
        let Some(text) = text.strip_suffix('\n') else {
            return invalid();
        };
        let mut lines = text.split('\n');
        let mut info = match (status, lines.next()) {
            (Some(0), Some("complete")) => Self::default(),
            (Some(6), Some(line)) if line.starts_with("incomplete ") => {
                // initial_sound supplies a separate witness, even if the
                // search cannot finish its first branch. Do not add it
                // to the search results or use it to infer completeness.
                Self {
                    fixed_witness: fixed,
                    ..Self::unavailable("search cutoff")
                }
            }
            (Some(2), Some(line)) if line.starts_with("unsupported ") => {
                return Self::unavailable("unsupported translation");
            }
            _ => return Self::unavailable("unexpected search status or header"),
        };
        for line in lines {
            if let Some(s) = line.strip_prefix("ok ") {
                let Ok(n) = s.parse::<i64>() else {
                    return invalid();
                };
                if n.to_string() != s {
                    return invalid();
                }
                if let Ok(byte) = u8::try_from(n) {
                    if !info.exits.insert(byte) {
                        return invalid();
                    }
                } else {
                    info.barrier.get_or_insert("non-byte model result");
                }
            } else if line.starts_with("ub ") {
                info.barrier = Some("UB reachable");
            } else if line.starts_with("unsupported ") {
                info.barrier.get_or_insert("unsupported execution");
            } else if line.starts_with("terminate ") {
                info.barrier.get_or_insert("termination reachable");
            } else {
                return invalid();
            }
        }
        // A complete normal-only set must also contain the fixed-policy
        // sample from this very input. No modular reduction of main's result.
        if info.barrier.is_none() && !fixed.is_some_and(|n| info.exits.contains(&n)) {
            info.barrier = Some("missing or inconsistent fixed-policy sample");
        }
        info
    }

    pub fn describe(&self, native: Option<u8>) -> String {
        let Some(n) = native else {
            return "inconclusive (no successful native exit)".into();
        };
        match (self.exits.contains(&n), self.barrier) {
            (true, None) => format!("{n} witnessed in the model"),
            (false, None) => format!("{n} excluded by the complete modeled set"),
            (true, Some(reason)) => {
                format!("{n} witnessed in the model, comparison inconclusive ({reason})")
            }
            (false, Some(reason)) if self.fixed_witness == Some(n) => {
                format!("{n} witnessed by fixed model run, comparison inconclusive ({reason})")
            }
            (false, Some(reason)) => format!("{n} inconclusive ({reason})"),
        }
    }

    pub fn oracle_check(&self, allowed: &[u8]) -> &'static str {
        if self.barrier.is_some() || allowed.is_empty() {
            "independent oracle comparison inconclusive"
        } else if self.exits == allowed.iter().copied().collect() {
            "complete modeled set agrees with the independent oracle"
        } else {
            "complete modeled set disagrees with the independent oracle"
        }
    }
}

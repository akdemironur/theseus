//! Four intervention points per call. Ordinary protected steps finish at
//! release. This small model uses a fixed circular array independently of
//! the sequentialization checker.
use super::Case;
use super::oracle::{Event::*, Log, accepts};

#[derive(Clone, Copy, PartialEq)]
enum Phase {
    Invoke,
    Lock,
    Release,
    Reply,
}

pub fn choices(case: &Case) -> Vec<usize> {
    // Preserve an overlapping pair even after shrinking to singleton scripts.
    let mut picks = vec![0, 1];
    picks.extend(case.3.iter().copied().map(usize::from));
    picks.resize(4 * (case.1.len() + case.2.len()), 0);
    picks
}

pub fn simulate(case: &Case, choices: &[usize]) -> Log {
    use Phase::*;
    let scripts = [&case.1, &case.2];
    let cap = usize::from(case.0);
    let mut cells = [0; 3];
    let (mut head, mut count) = (0, 0);
    let mut lock = None;
    let mut pc = [0, 0];
    let mut success = [false; 2];
    let mut out = [123; 2];
    let mut phase = [Invoke; 2];
    let mut visible = Log::new();
    for &pick in choices {
        let runnable = |t: usize| pc[t] < scripts[t].len() && (phase[t] != Lock || lock.is_none());
        let t = if runnable(pick) { pick } else { 1 - pick };
        assert!(runnable(t));
        phase[t] = match phase[t] {
            Invoke => {
                visible.push(Call(t));
                Lock
            }
            Lock => {
                assert_eq!(lock.replace(t), None);
                Release
            }
            Release => {
                assert_eq!(lock.take(), Some(t));
                let arg = scripts[t][pc[t]];
                if arg == 0 {
                    success[t] = count != 0;
                    if success[t] {
                        out[t] = cells[head];
                        head = (head + 1) % cap;
                        count -= 1;
                    }
                } else {
                    success[t] = count < cap;
                    if success[t] {
                        cells[(head + count) % cap] = arg;
                        count += 1;
                    }
                }
                Reply
            }
            Reply => {
                visible.push(Ret(t, success[t], out[t]));
                pc[t] += 1;
                Invoke
            }
        };
        let contents: Vec<_> = (0..count).map(|j| cells[(head + j) % cap]).collect();
        assert!(
            accepts(case, &visible, false, Some(&contents)),
            "prefix {visible:?} does not explain {contents:?}, case {case:?}, choices {choices:?}"
        );
    }
    assert!(lock.is_none());
    visible.push(Size(count as u8));
    assert!(accepts(case, &visible, true, None));
    visible
}

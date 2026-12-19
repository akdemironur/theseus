//! Independent FIFO sequentialization checker. No access to schedule choices,
//! lock state, queue representation or hidden operation points.
use super::Case;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Event {
    Call(usize),
    Ret(usize, bool, u8),
    Size(u8),
}
use Event::*;

pub type Log = Vec<Event>;

pub fn parse(text: &str) -> Option<Log> {
    text.split(' ')
        .map(|token| match token {
            "c0" => Some(Call(0)),
            "c1" => Some(Call(1)),
            _ => {
                let fields = token.split(':').collect::<Vec<_>>();
                let byte = |s: &str| {
                    let v = s.parse::<u8>().ok()?;
                    (v.to_string() == s).then_some(v)
                };
                match &fields[..] {
                    ["s", n] => Some(Size(byte(n)?)),
                    [t @ ("r0" | "r1"), b @ ("0" | "1"), out] => {
                        Some(Ret(usize::from(*t == "r1"), *b == "1", byte(out)?))
                    }
                    _ => None,
                }
            }
        })
        .collect()
}

#[derive(Debug)]
struct Invocation {
    tid: usize,
    begin: usize,
    arg: u8,
    old: u8,
    reply: Option<(usize, bool, u8)>,
}

// A pending operation can be omitted by stopping the search, or included
// with the response forced by the selected serialization. A completed call
// cannot be omitted. The queue target is used only by prefix tests.
fn search(
    cap: usize,
    calls: &[Invocation],
    used: u32,
    queue: &[u8],
    size: Option<u8>,
    target: Option<&[u8]>,
) -> bool {
    let done = |idx: usize| used & (1 << idx) != 0;
    if calls
        .iter()
        .enumerate()
        .all(|(i, c)| done(i) || c.reply.is_none())
        && size.is_none_or(|s| queue.len() == usize::from(s))
        && target.is_none_or(|q| q == queue)
    {
        return true;
    }
    for (i, next) in calls.iter().enumerate() {
        if done(i)
            || calls.iter().enumerate().any(|(j, p)| {
                !done(j)
                    && ((next.tid == p.tid && p.begin < next.begin)
                        || p.reply.is_some_and(|(t, _, _)| t < next.begin))
            })
        {
            continue;
        }
        let mut after = queue.to_vec();
        let mut value = next.old;
        let ok = if next.arg == 0 {
            if after.is_empty() {
                false
            } else {
                value = after.remove(0);
                true
            }
        } else if after.len() == cap {
            false
        } else {
            after.push(next.arg);
            true
        };
        if next.reply.is_none_or(|(_, b, x)| (b, x) == (ok, value))
            && search(cap, calls, used | (1 << i), &after, size, target)
        {
            return true;
        }
    }
    false
}

pub fn accepts(case: &Case, log: &[Event], complete: bool, target: Option<&[u8]>) -> bool {
    let scripts = [&case.1, &case.2];
    let mut pc = [0, 0];
    let mut pending: [Option<usize>; 2] = [None, None];
    let mut out = [123, 123];
    let mut calls: Vec<Invocation> = Vec::new();
    let mut size = None;
    for (time, &event) in log.iter().enumerate() {
        match event {
            Call(t) if t < 2 && pc[t] < scripts[t].len() && pending[t].is_none() => {
                pending[t] = Some(calls.len());
                calls.push(Invocation {
                    tid: t,
                    begin: time,
                    arg: scripts[t][pc[t]],
                    old: out[t],
                    reply: None,
                });
                pc[t] += 1;
            }
            Ret(t, ok, value) if t < 2 => {
                let Some(idx) = pending[t].take() else {
                    return false;
                };
                calls[idx].reply = Some((time, ok, value));
                out[t] = value;
            }
            Size(n)
                if time + 1 == log.len()
                    && pending == [None, None]
                    && pc == [scripts[0].len(), scripts[1].len()] =>
            {
                size = Some(n);
            }
            _ => return false,
        }
    }
    (!complete || size.is_some()) && search(usize::from(case.0), &calls, 0, &[], size, target)
}

// Exhaust all visible orders, Boolean results and returned values for
// one invocation per thread. Include every independently legal prefix.
pub fn small(
    case: &Case,
) -> (
    std::collections::BTreeSet<Log>,
    std::collections::BTreeSet<Log>,
) {
    use std::collections::BTreeSet;
    assert!(case.1.len() == 1 && case.2.len() == 1);
    let replies = |t: usize, arg: u8| {
        let mut values = vec![Ret(t, false, 123)];
        if arg == 0 {
            values.extend((1..=3).map(|v| Ret(t, true, v)));
        } else {
            values.push(Ret(t, true, 123));
        }
        values
    };
    let (mut complete, mut prefixes) = (BTreeSet::new(), BTreeSet::new());
    // Each of the six choices of two positions for worker zero fixes a
    // unique interleaving of the two call/response pairs.
    for i in 0..3 {
        for j in i + 1..4 {
            for a in replies(0, case.1[0]) {
                for b in replies(1, case.2[0]) {
                    let mut log = vec![Call(1), b];
                    log.insert(i, Call(0));
                    log.insert(j, a);
                    for k in 0..=4 {
                        if accepts(case, &log[..k], false, None) {
                            prefixes.insert(log[..k].to_vec());
                        }
                    }
                    for size in 0..=case.0 {
                        log.push(Size(size));
                        if accepts(case, &log, true, None) {
                            complete.insert(log.clone());
                        }
                        log.pop();
                    }
                }
            }
        }
    }
    (complete, prefixes)
}

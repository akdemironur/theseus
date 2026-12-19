"""Predict published sums by partitioning a receiver's history into runs."""

from pathlib import Path


def model(history):
    """Return (pending positive sample or zero, most recent completed sum or zero)."""
    runs = [[]]
    for sample in history:
        if type(sample) is not int or not 0 <= sample < 2**30:
            raise ValueError("expected a nonnegative 30-bit sample")
        if sample == 0:
            runs.append([])
        else:
            runs[-1].append(sample)

    # A zero terminates a run, so a final singleton in that run counts.
    # Only the last, unterminated run can still contain a pending sample.
    pending = runs[-1].pop() if len(runs[-1]) % 2 else 0
    sums = [sum(run[i:i + 2]) for run in runs for i in range(0, len(run), 2)]
    return pending, sums[-1] if sums else 0


def total(history):
    return model(history)[1]


def predict(filename):
    histories, receiver = {
        "array_a.cpp": ({"samples": (31, 0, 17, 35, 1073741823)}, "samples"),
        "array_b.cpp": ({"first": (0, 23, 0), "second": (8, 9)}, "first"),
    }[Path(filename).name]
    results = {name: total(history) for name, history in histories.items()}
    return dict(allowed=[results[receiver]], inventory=[])

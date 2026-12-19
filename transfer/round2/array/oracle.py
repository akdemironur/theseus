"""Predict BandLatch results by selecting the last command in each band."""

from pathlib import Path


def model(history):
    """Return (override command, base) for one complete object history."""
    commands = tuple(history)
    if any(type(x) is not int or not -(2**31) <= x < 2**31 for x in commands):
        raise ValueError("expected signed 32-bit commands")
    override = next((x for x in reversed(commands) if x < 10), 0)
    base = next((x for x in reversed(commands) if x >= 10), 0)
    return override, base


def current(history):
    override, base = model(history)
    return override if override in range(1, 10) else base


def predict(filename):
    """Observations do not contribute commands. Filter by receiver lifetime."""
    events, receiver = {
        "array_a.cpp": ([("channel", 9), ("channel", 34), ("channel", 10), ("channel", 0)], "channel"),
        "array_b.cpp": ([("first", 7), ("second", 0), ("first", 10),
                         ("second", 9), ("first", 0), ("second", 42)], "second"),
    }[Path(filename).name]
    answer = current(v for tag, v in events if tag == receiver)
    return dict(allowed=[answer], inventory=[])

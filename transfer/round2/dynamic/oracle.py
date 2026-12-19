"""Echo predictions by partitioning each receiver history into intervals."""
from pathlib import Path


def intervals(history):
    """A matching adjacent pair ends its interval. Neither element is reused."""
    start = 0
    while start < len(history):
        end = next((j for j in range(start + 1, len(history))
                    if history[j][1] == history[j - 1][1]), None)
        yield history[start][0], history[end][0] if end is not None else None
        if end is None:
            break
        start = end + 1


def predict_lifetimes(objects, events):
    """Objects are in construction order. Ordinals span all receivers."""
    if any(type(x) is not int or not -(2**31) <= x < 2**31 for _, x in events):
        raise ValueError("expected signed 32-bit samples")
    if len(set(objects)) != len(objects) or any(owner not in objects for owner, _ in events):
        raise ValueError("invalid receiver")
    spans = []
    for owner in objects:
        local = [(i, x) for i, (tag, x) in enumerate(events) if tag == owner]
        spans.extend((start, end, owner) for start, end in intervals(local))
    live, trace = {}, []
    for identity, (start, end, owner) in enumerate(sorted(spans)):
        trace.append((start, "acquire", identity))
        if end is None:
            live[owner] = identity
        else:
            trace.append((end, "release", identity))
    inventory = [[action, i] for _, action, i in sorted(trace)]
    inventory.extend(["release", live[o]] for o in reversed(objects) if o in live)
    return live, inventory, len(spans)


def sample(values):
    live, inventory, _ = predict_lifetimes(["echo"], [("echo", x) for x in values])
    return dict(waiting="echo" in live, inventory=inventory)


def predict(filename):
    name = Path(filename).name
    if name == "dynamic_a.cpp":
        prefix = [9, 4, 4]
        first = sample(prefix)["waiting"]
        values = prefix if first else prefix + [0]
        final = sample(values)
        observations = [first] if first else [first, final["waiting"]]
        result = 11 if first else 73 if final["waiting"] else 16
        objects, scalars = ["signal"], 0
        events = [("signal", x) for x in values]
    elif name == "dynamic_b.cpp":
        objects, scalars = ["original", "mirror"], 1
        events = [("original", 11), ("mirror", 11), ("original", 3), ("original", 11)]
        live, _, _ = predict_lifetimes(objects, events)
        observations = ["mirror" in live]
        if observations[0]:
            observations.append("original" in live)
        result = 94 if all(observations) else 35
    else:
        raise ValueError("unknown Echo caller")
    live, inventory, acquisitions = predict_lifetimes(objects, events)
    slots = scalars + 4 * len(objects) + 2 * (len(events) + acquisitions) + len(observations)
    return dict(allowed=[result], waiting=observations, before_cleanup=live,
                inventory=inventory, slots=slots)

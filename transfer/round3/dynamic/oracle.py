"""Predict Gauge observations from histories grouped by receiver and range."""
from pathlib import Path


def forecast(owners, readings):
    """Receivers in declaration order, (receiver, signed reading) pairs in time order."""
    if len(set(owners)) != len(owners):
        raise ValueError("receiver names must be distinct")
    if any(o not in owners or type(x) is not int or not -(2**31) <= x < 2**31
           for o, x in readings):
        raise ValueError("expected known receiver and signed 32-bit reading")

    accepted = [(o, x) for o, x in readings if x >= 1]
    replaced = {}
    final = {}
    for owner in owners:
        final[owner] = {}
        for bank, domain in (("low", range(1, 50)), ("high", range(50, 2**31))):
            series = [[i, x] for i, (o, x) in enumerate(accepted) if o == owner and x in domain]
            final[owner][bank] = series[-1] if series else None
            # Each adjacent pair determines when the older sample expires.
            for (older, _), (newer, _) in zip(series, series[1:]):
                replaced[newer] = older

    inventory = []
    for i in range(len(accepted)):
        inventory.append(["acquire", i])
        if i in replaced:
            inventory.append(["release", replaced[i]])
    for owner in reversed(owners):
        for bank in ("low", "high"):
            node = final[owner][bank]
            if node is not None:
                inventory.append(["release", node[0]])
    return final, inventory


def sample(values):
    final, inventory = forecast(["one"], [("one", x) for x in values])
    return dict(covered=all(final["one"].values()), inventory=inventory)


def predict(filename):
    name = Path(filename).name
    if name == "dynamic_a.cpp":
        owners = ["station"]
        values = [50, 0]
        seen = [sample(values)["covered"]]
        if seen[0]:
            answer = 23
        else:
            values.append(49)
            seen.append(sample(values)["covered"])
            answer = 68 if seen[-1] else 24
        readings = [("station", x) for x in values]
    elif name == "dynamic_b.cpp":
        owners = ["bridge"]
        readings = [("bridge", 13)]
        seen = [sample([13])["covered"]]
        if seen[0]:
            answer = 37
        else:
            owners.append("remote")
            readings += [("remote", 77), ("bridge", 65), ("remote", 88), ("bridge", 13)]
            final, _ = forecast(owners, readings)
            seen.append(all(final["bridge"].values()))
            if seen[-1]:
                seen.append(all(final["remote"].values()))
            answer = 109 if len(seen) == 3 and not seen[-1] else 47
    else:
        raise ValueError("unknown Gauge caller")
    final, inventory = forecast(owners, readings)
    slots = 5 * len(owners) + len(seen) + 2 * (len(readings) + sum(x > 0 for _, x in readings))
    return dict(allowed=[answer], covered=seen, before_cleanup=final, inventory=inventory, slots=slots)

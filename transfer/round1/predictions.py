"""Mathematical model for the frozen draw domains, independent of C++ rendering."""
from record import oracle as records
from lag import oracle as lag
from ticket import oracle as ticket
from paired import oracle as paired


def sample_lives(count):
    # Every sample lives until the second following sample or destruction.
    events = []
    for i in range(count):
        events.append(["acquire", i])
        if i >= 2:
            events.append(["release", i-2])
    return events + [["release", i] for i in range(max(0, count-2), count)]


def standalone(family, name):
    if family == "record":
        x = {"record_a.cpp": records.record_a, "record_b.cpp": records.record_b}[name]()
        return dict(allowed=[x], inventory=[])
    if family == "lag":
        return dict(**lag.predict()[name], inventory=sample_lives({"lag_a.cpp": 1, "lag_b.cpp": 3}[name]))
    if family == "ticket":
        return ticket.predict(name)
    if (family, name) == ("paired", "redeem.cpp"):
        return paired.predict(2, True, True, 73)
    raise ValueError((family, name))


def generated(family, item):
    item.validate(family)
    a, b, c, v, _ = item
    if family == "record":
        history = [v+1] + [[], [v+1], [v], [v+4]][b] + [v+4]*c
        return dict(allowed=[records.prior(history)], leader=max(history), inventory=[])
    if family == "lag":
        samples = [v+1, v+2, v+1][:b+1]
        return dict(allowed=[v+21 if len(samples) >= 2 else 7], inventory=sample_lives(len(samples)),
                    retained=lag.retained(samples))
    if family == "ticket":
        other = int(a != 0)
        events = [["acquire", 0]] if other else []
        issued = a != 2
        if issued:
            events.append(["acquire", other])
        if issued and b:
            events.append(["release", other])
        if b == 2:
            events.append(["acquire", other + int(issued)])
        live = (issued and b == 0) or b == 2
        if other:
            events.append(["release", 0])
        if live:
            events.append(["release", other + int(issued and b == 2)])
        return dict(allowed=[v+41 if live else 31], inventory=events, vacant=not live)
    return paired.predict([1, 2, 2, 3][b], b != 1, bool(a), v+81)

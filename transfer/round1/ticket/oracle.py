"""Mathematical predictions using allocation ordinals starting from zero.

No program text, interpreter, proof, or compiler output is an input.
A holding is None or a pair (allocation ordinal, payload).
"""

MAX = 2**31 - 1


def positive(x):
    if type(x) is not int or not 1 <= x <= MAX:
        raise ValueError("expected a positive signed int")
    return x


def retire(holding):
    return [] if holding is None else [["release", holding[0]]]


def exchange(previous, x, fresh):
    """Return the new holding and the ownership events of one request.

    fresh is the number of successful allocations across all live and
    retired objects before this request. Only positive requests use it.
    """
    if type(x) is not int or not -2**31 <= x <= MAX:
        raise ValueError("request outside signed int")
    if type(fresh) is not int or fresh < 0:
        raise ValueError("invalid acquisition count")
    if previous is not None:
        identity, payload = previous
        positive(payload)
        if type(identity) is not int or not 0 <= identity < fresh:
            raise ValueError("previous allocation must precede the next one")
    if x < 0:
        return previous, []
    chosen = (fresh, x) if x else None
    acquired = [["acquire", fresh]] if x else []
    return chosen, acquired + retire(previous)


def slots(objects, observations, requests):
    """Whole-scope charge, including destruction of every declared object."""
    return 4 * objects + observations + sum(4 if x > 0 else 2 for x in requests)


def ticket_a(issue=13, recovery=29):
    first, create = exchange(None, positive(issue), 0)
    cleared, cancel = exchange(first, 0, 1)
    final, recover = exchange(cleared, positive(recovery), 1)
    tests = [cleared is None, final is None]
    score = 21 if not tests[0] else 22 if tests[1] else 67
    return dict(allowed=[score], vacant=tests, before_cleanup=[final],
                inventory=create + cancel + recover + retire(final),
                slots=slots(1, 2, [issue, 0, recovery]))


def ticket_b(first=23, other=23, replacement=23):
    old, start = exchange(None, positive(first), 0)
    peer, independent = exchange(None, positive(other), 1)
    renewed, replace = exchange(old, positive(replacement), 2)
    tests = [peer is None, renewed is None]
    return dict(allowed=[35 if any(tests) else 79], vacant=tests,
                before_cleanup=[renewed, peer],
                inventory=start + independent + replace + retire(peer) + retire(renewed),
                slots=slots(2, 2, [first, other, replacement]))


def predict(source):
    if source == "ticket_a.cpp":
        return ticket_a()
    if source == "ticket_b.cpp":
        return ticket_b()
    raise ValueError("unknown ticket caller")

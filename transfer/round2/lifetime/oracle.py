"""Deposit predictions from mathematical holdings and global acquisition ordinals."""

MINIMUM = 10
MAXIMUM = 2**31 - 1


def retire(holding):
    """End the disposal right if a committed amount exists."""
    return [] if holding is None else [["release", holding[0]]]


def submit(previous, cents, fresh):
    """Return the resulting holding and the ordered allocation observations.

    A holding is None or (ordinal, amount). Every submission consumes one
    ordinal, including a rejection. Use the same counter across receivers.
    """
    if type(cents) is not int or not -2**31 <= cents <= MAXIMUM:
        raise ValueError("expected signed 32-bit cents")
    if type(fresh) is not int or fresh < 0:
        raise ValueError("invalid acquisition ordinal")
    if previous is not None:
        identity, amount = previous
        if type(identity) is not int or not 0 <= identity < fresh:
            raise ValueError("prior identity must precede this acquisition")
        if type(amount) is not int or not MINIMUM <= amount <= MAXIMUM:
            raise ValueError("invalid committed amount")
    candidate = (fresh, cents)
    accepted = cents >= MINIMUM
    kept, discarded = (candidate, previous) if accepted else (previous, candidate)
    return kept, [["acquire", fresh], *retire(discarded)]


def unfunded(holding):
    return holding is None


def slots(objects, observations, submissions):
    """Include construction, all calls and eventual destruction."""
    return 4 * (objects + submissions) + observations


def lifetime_a():
    opening, decline = submit(None, 9, 0)
    secured, fund = submit(opening, 10, 1)
    final, preserve = submit(secured, 0, 2)
    tests = [unfunded(opening), unfunded(final)]
    answer = 14 if not tests[0] else 15 if tests[1] else 57
    return dict(allowed=[answer], unfunded=tests, before_cleanup=[final],
                inventory=decline + fund + preserve + retire(final), slots=slots(1, 2, 3))


def lifetime_b():
    utility, bill = submit(None, 17, 0)
    rent, rent_bill = submit(None, 17, 1)
    carried, rollback = submit(utility, 5, 2)
    renewed, replace = submit(rent, 17, 3)
    tests = [unfunded(renewed), unfunded(carried)]
    answer = 83 if not any(tests) else 56
    return dict(allowed=[answer], unfunded=tests, before_cleanup=[renewed, carried],
                inventory=bill + rent_bill + rollback + replace + retire(carried) + retire(renewed),
                slots=slots(2, 2, 4))


def predict(source):
    if source == "lifetime_a.cpp":
        return lifetime_a()
    if source == "lifetime_b.cpp":
        return lifetime_b()
    raise ValueError("unknown deposit caller")

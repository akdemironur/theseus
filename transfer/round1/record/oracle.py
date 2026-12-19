"""Mathematical predictions from complete histories of signed int offers."""


def model(offers):
    """Return the final maximum and the prefix maximum before its first hit."""
    history = (0, *offers)
    leader = max(history)
    first = history.index(leader)
    return leader, max(history[:first], default=0)


def prior(offers):
    return model(offers)[1]


def answer(tagged_offers, receiver):
    """Select offers by lifetime identity. An object's empty history is valid."""
    return prior(x for name, x in tagged_offers if name == receiver)


def record_a():
    return prior([16, 37, 37, 25])


def record_b():
    return answer([
        ("active", 0),
        ("active", 9),
        ("nearby", 50),
        ("active", 3),
        ("nearby", 61),
        ("active", 14),
    ], "active")

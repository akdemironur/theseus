"""Choose a service tier by counting the channels with an unmatched request."""
from lifetime import oracle as registrations


def predict(first, second, fallback, order, requests):
    if not all(1 <= x <= 119 for x in (first, second, fallback)):
        raise ValueError("samples outside the native observation interval")
    if sorted(order) != [0, 1]:
        raise ValueError("expected the two different channels")
    calls = [(order.index(k), x) for k, x in requests]
    resources = registrations.trace(2, calls)
    available = sum(resources["active"])
    return dict(resources, channels=available, allowed=[[0, fallback, first + second][available]])


def fixed():
    return predict(29, 30, 19, [0, 1], [(0, 17), (1, 12), (0, 91)])

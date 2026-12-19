"""Predictions from sample counts and the suffix of the complete input history."""
import json


def retained(values):
    """One-based sample ordinals distinguish equal integers without address arithmetic."""
    return list(enumerate(values, start=1))[-2:]


def outcome(values, checks, otherwise):
    """Each check gives a prefix length, the readiness selecting return, and its value."""
    observations = []
    for count, expected, result in checks:
        ready = count >= 2
        observations.append(ready)
        if ready == expected:
            consumed = values[:count]
            break
    else:
        consumed = values
        result = otherwise
    return {
        "allowed": [result],
        "readiness": observations,
        "retained_before_exit": retained(consumed),
        "evicted_ordinals": list(range(1, len(consumed) - 1)),
        "retained_after_exit": [],
    }


def predict():
    return {
        "lag_a.cpp": outcome([14], [(0, True, 1), (1, True, 2)], 17),
        "lag_b.cpp": outcome([9, 4, 4], [(2, False, 3), (3, True, 23)], 5),
    }


if __name__ == "__main__":
    print(json.dumps(predict(), indent=2, sort_keys=True))

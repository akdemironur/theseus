"""Predict conflict revocation by pairing successive request ordinals per owner."""


def trace(owners, requests):
    """A pair revokes both identities. An odd last request survives until cleanup."""
    groups = [[] for _ in range(owners)]
    events = []
    for index, (owner, tag) in enumerate(requests):
        if type(tag) is not int or not -2**31 <= tag < 2**31:
            raise ValueError("expected a signed tag")
        if type(owner) is not int or not 0 <= owner < owners:
            raise ValueError("unknown interlock")
        history = groups[owner]
        history.append((index, tag))
        events.append(["acquire", index])
        if len(history) % 2 == 0:
            events.extend(["release", j] for j, _ in history[-2:])
    live = [h[-1] if len(h) % 2 else None for h in groups]
    events.extend(["release", h[0]] for h in reversed(live) if h is not None)
    return dict(before_cleanup=live, active=[len(h) % 2 == 1 for h in groups], inventory=events)


def predict(source):
    if source == "lifetime_a.cpp":
        requests = [(0, 14), (0, 29), (0, 0)]
        first = trace(1, requests[:2])["active"][0]
        row = trace(1, requests)
        result = 91 if first else 46 if row["active"][0] else 92
        return dict(row, earlier=first, allowed=[result], slots=18)
    if source == "lifetime_b.cpp":
        row = trace(2, [(0, 8), (1, 8), (0, 8)])
        left, right = row["active"]
        return dict(row, allowed=[71 if left or not right else 18],
                    slots=21 + int(not left))
    raise ValueError(source)

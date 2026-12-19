"""Predict lifetime events by acquisition ordinal and retirement deadline."""


def predict(samples, admitted, ticket_first, reward):
    # Admission, when present, lies between the first two sample times.
    arrivals = ["A"] + (["ticket"] if admitted else []) + ["B", "C"][:samples-1]
    order = {key: i for i, key in enumerate(arrivals)}
    ledger = [["acquire", i] for i in range(len(arrivals))]
    queue = [x for x in arrivals if x != "ticket"]
    expired, kept = queue[:-2], queue[-2:]
    ready = len(kept) == 2
    accepted = admitted and ready
    cancelled = ["ticket"] if accepted else []
    on_exit = ["ticket"] if admitted and not accepted else []
    retired = expired + cancelled + (kept + on_exit if ticket_first else on_exit + kept)
    return dict(allowed=[reward if accepted else 13], admitted=admitted, ready=ready,
                redeemed=accepted, inventory=ledger + [["release", order[k]] for k in retired])

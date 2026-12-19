"""Price schedule and commitment lifetimes, independent of C++ statement order."""


def predict(base, promotion, revisions):
    # The final eligible payment survives. An ineligible one expires at
    # its own arrival. A superseded payment expires at the next acceptance.
    eligible = [i for i, value in enumerate(revisions) if value >= 10]
    events = []
    for i in range(len(revisions)):
        events.append(["acquire", i])
        if i not in eligible:
            events.append(["release", i])
        elif i != eligible[0]:
            events.append(["release", eligible[eligible.index(i) - 1]])
    if eligible:
        events.append(["release", eligible[-1]])
    return dict(allowed=[base if eligible else promotion], committed=eligible[-1:] or [],
                inventory=events)

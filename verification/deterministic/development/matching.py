"""Exact compiler receipts for the two ownership shapes in the four-arm experiment."""
import json

from predecessor import require, same

ARMS = ("direct", "matcher", "adapter", "both")
PREFIX = "Theseus.Tests.Match"
CASES = {"Queue": "AB", "Unique": "BC"}
METHODS = {
    "Queue": ("byHand planned paths provider sequential", "callA callB"),
    "Unique": ("provider gatherManual gatherMatched assemble", "openB openC callB callC linkC"),
}


def endpoints():
    names = ["Queue.provider", "Unique.provider", "Queue.callA", "Queue.callB", "Unique.openB", "Unique.openC"]
    names += [shape + "." + arm + suffix for shape, links in CASES.items()
              for suffix in ["", *links] for arm in ARMS]
    return ["matched " + PREFIX + n for n in names]


def axioms(shape):
    before, clients = METHODS[shape]
    names = [*before.split(), *ARMS, "other", "install", *clients.split()]
    names += [arm + suffix for arm in ARMS for suffix in CASES[shape]]
    names += ["wrongAdapter", "missingPermission"]
    def expected(name):
        if shape == "Queue" and name == "wrongAdapter":
            return "[propext]"
        return "[propext, Classical.choice, Quot.sound]"
    return [f"'{PREFIX}{shape}.{name}' depends on axioms: {expected(name)}" for name in names]


def recipe(shape):
    queue = shape == "Queue"
    root = "v1/s7:Theseuss5:Tests" + ("s10:MatchQueues7:planned/" if queue
                                     else "s11:MatchUniques13:gatherMatched/")

    def leaf(origin, *path):
        return dict(origin=root + origin, path=list(path))

    def pair(index, left, right):
        return dict(picked=dict(both=[left, right]),
                    permutation=dict(both=[leaf(index + ".0", 0), right.get("permutation", leaf(index + ".1"))]))

    tail = leaf("0.1", 1) if queue else pair("1.1", leaf("0.1.0", 1, 0), leaf("0.0.1", 0))
    count = 2 if queue else 3
    return dict(version=1, backtrack=queue, limit=256, total=count, tried=count, skipped=[], root=root,
                remaining="iprop(slice γ s.base g q.cells ∗ storage γ s)" if queue else "asset γ r",
                recipe=pair("1", leaf("0.0.0", 0, 0), tail))


def check(tag, lines):
    if tag == "compile-MatchAudit":
        same(lines, endpoints(), "matching endpoints")
    for shape in CASES:
        if tag == "compile-Match" + shape:
            require(lines, "missing matching trace")
            # Lean prints one compact, sorted object. Compare its bytes too, so
            # duplicate keys or second traces cannot shadow the selected leaves.
            trace = json.dumps(recipe(shape), sort_keys=True, separators=(",", ":"), ensure_ascii=False)
            same(lines[0], trace, "matching trace")
            same(lines[1:], axioms(shape), "matching axioms")

"""Specify histories separately from the renderer. No inspection of a translated program."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from dynamic import oracle as split
from lifetime import oracle as conflict
from paired import oracle as aggregate

# Avoid collision with the Python array module.
spec = spec_from_file_location("fold", Path(__file__).parent / "array/oracle.py")
fold = module_from_spec(spec)
spec.loader.exec_module(fold)


def standalone(family, name):
    if family == "paired":
        if name != "aggregate.cpp":
            raise ValueError(name)
        return aggregate.fixed()
    return {"array": fold, "dynamic": split, "lifetime": conflict}[family].predict(name)


def generated(family, item):
    item.validate(family)
    layout, variant, test, x, _ = item
    if family == "array":
        samples = [[0, x+2], [x+1, 0], [x+1, x+2], [x+1, x+2, x+9, 0]][variant]
        pending, total = fold.model(samples)
        return dict(allowed=[total], pending=pending, inventory=[], other=[49] if layout else [])
    if family == "dynamic":
        start = x + (50 if layout else 1)
        complement = x + (1 if layout else 50)
        suffix = [[0], [], [50 if layout else 49], [complement], [complement, start]][variant]
        resources = split.sample([start, *suffix])
        truth = resources["covered"] != (test == 1)
        return dict(resources, allowed=[x + (50 if truth else 1)])
    owners = [1, 0] if layout else [0, 1]
    initial, collision, extra, recovery = [(k, x+i) for i, k in enumerate([0, 0, 1, 0])]
    histories = [[initial, collision], [initial], [initial, collision, extra],
                 [initial, extra], [initial, collision, extra, recovery]]
    calls = histories[variant]
    if family == "paired":
        return aggregate.predict(x+7, x+11, x+3, owners, calls)
    resources = conflict.trace(2, [(owners.index(k), value) for k, value in calls])
    l, r = (resources["active"][owners.index(k)] for k in [0, 1])
    truth = [l, l and r, not l or r][test]
    return dict(resources, allowed=[x + (10 if truth else 20)])

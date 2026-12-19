"""Predict from histories and lifetime ordinals without inspecting emitted statements."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from dynamic import oracle as echo
from lifetime import oracle as deposit
from paired import oracle as pricing

# The standard library has its own 'array' module.
spec = spec_from_file_location("band", Path(__file__).parent / "array/oracle.py")
band = module_from_spec(spec)
spec.loader.exec_module(band)


def standalone(family, name):
    if family == "paired":
        if name != "quote.cpp":
            raise ValueError(name)
        return pricing.predict(55, 7, [14, 9])
    return {"array": band, "dynamic": echo, "lifetime": deposit}[family].predict(name)


def generated(family, item):
    item.validate(family)
    layout, scenario, condition, n, _ = item
    price, promo = 10+n, n % 9 + 1
    if family == "array":
        history = [price] + [promo]*bool(scenario) + [9]*(condition == 1)
        history += [price+12]*(scenario > 1) + [0]*(scenario % 2) + [10]*(condition == 2)
        return dict(allowed=[band.current(history)], inventory=[], lanes=band.model(history))
    if family == "dynamic":
        histories = [[promo], [promo]*2, [promo, price, price], [promo, price, price, 0]]
        status = echo.sample(histories[scenario])
        if condition == 1:
            answer = price if status["waiting"] else 3
        else:
            answer = 5 if status["waiting"] else price
        return dict(status, allowed=[answer])
    if family == "lifetime":
        amendments = [[], [9], [price, 9], [price, price]][scenario]
        requests = [(1, price)]*bool(layout) + [(0, promo)]*(layout != 1)
        requests += [(0, x) for x in amendments] + [(1, 0)]*(layout == 2)
        holdings, inventory = [None, None], []
        for i, (owner, cents) in enumerate(requests):
            holdings[owner], events = deposit.submit(holdings[owner], cents, i)
            inventory.extend(events)
        for holding in reversed(holdings):
            inventory.extend(deposit.retire(holding))
        return dict(allowed=[8 if holdings[0] is None else price+31],
                    before_cleanup=holdings, inventory=inventory)
    payments = [[], [9], [price], [price, 0], [price, price+5]][scenario]
    return pricing.predict(price+2, promo, payments)

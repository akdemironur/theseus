"""Targeted in-memory changes to genuine worker records. The original files stay read-only."""
from argparse import ArgumentParser
from pathlib import Path

from audit import (JOBS, PREFIX, RADIX, WITNESS, check, compare, control,
                   layout, parse, read, statements, summary, visibility, workers)


def reject(test, reason):
    try:
        test()
    except ValueError as exc:
        check(reason in str(exc), f"wrong rejection {exc}")
        print("rejected", reason)
        return
    raise AssertionError(f"accepted {reason}")


def run(out):
    jobs = layout([read(out / "jobs.json")[job] for job in JOBS])
    batch = {label: (mod, search) for label, mod, search in workers(jobs)}
    injected = control(out, batch["invoke-Award"][1])
    print("rejected", " -> ".join(injected["path"]))
    name = "invoke-Unique"
    data = parse(out, name, *batch[name])
    graph, parents, attrs, keys, aliases = data
    profile = statements("unique",jobs["unique"])["workers"]["Unique"]

    def test(g=graph, a=attrs, duplicate=aliases):
        return summary("unique","Unique","invoke",jobs["unique"],
                       (g,parents,a,keys,duplicate),profile,{})

    test()
    caller = "InvokeCases.Unique.caller"
    reject(lambda: test(duplicate=[*aliases, ["Injected", caller, PREFIX + "Unique"]]),
           "shadowed worker payload")
    reject(lambda: test(a=[row for row in attrs if row[1] != "cpp_ledger"]),
           "changed active labels")
    clients = [row for row in attrs if row[1] == RADIX + "cppClient"]
    reject(lambda: test(a=[row for row in attrs if row not in clients] + clients[::-1]),
           "dispatch precedence")
    reject(lambda: visibility("unique", "Unique", {**parents,"Theseus.Applications.OwnerMove":[]}),
           "application barrier")
    row = graph[caller]
    hijacked = {**graph, caller: ("WrongOwner", *row[1:])}
    reject(lambda: test(g=hijacked), "unexpected handwritten or missing declaration")
    tainted = {**graph, caller: (*row[:-2], [*row[-2],WITNESS], [*row[-1],WITNESS])}
    reject(lambda: test(g=tainted), f"{caller} uses forbidden input")
    reject(lambda: compare(data, (tainted,*data[1:])), "changed type or value dependencies")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    run(p.parse_args().out.resolve(strict=True))

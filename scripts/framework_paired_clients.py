"""Opt-in post-repair paired clients. No first-round or second-round credit."""
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
import json
import shutil

import framework_accept_history as H
from framework_accept_history import E, digest, read, same, check as require

ROUND = "transfer/round2"
READERS = [*H.FUZZ_READERS, "transfer/round1/observations.py"]
READERS += [f"{ROUND}/{p}/oracle.py" for p in ("dynamic", "lifetime", "paired")]
READERS += [f"{ROUND}/{m}.py" for m in ("streams", "predictions", "inputs", "attempt", "generators", "assist")]
INPUTS = [*READERS, f"{ROUND}/array/oracle.py", "fuzz/examples/transfer2.rs",
          "scripts/framework_paired_clients.py", "fuzz/Cargo.toml", "fuzz/Cargo.lock"]
SEED = 84027311
DRAWS = [[0, 0, 0, 46, 21], [1, 0, 2, 8, 14], [0, 1, 1, 22, 11],
         [1, 4, 1, 34, 6], [1, 1, 1, 16, 25], [0, 3, 2, 42, 7]]
SHRINKS = "78375beb0e3c4513875f151ccc8be5d61d4fd20a48a30b7beb7691819c54ca43"
PER_CASE = {"Program", "Caller", "Link", "Safety", "Witness", "Wrong"}
EXPECTED = dict(seed=SEED, drawn=6, generator_replays=6, candidates=56, clients=9,
                early=6, controls=9, modules=80, providers=2, native=36, searches=9)


@lru_cache(maxsize=1)
def readers():
    # Only the installed validator sources are trusted. The evidence directory
    # and the build being checked are never added to Python's module search.
    return H.load_readers(H.PROJECT, READERS)


def select(work, run):
    m = readers()
    g = m["generators"]
    path = work / "draws.json"
    if run:
        g.prepare()
        drawn = g.streams("paired", "draw", SEED=SEED, TESTS=6)
        same(drawn, DRAWS, "fresh draw")
        replayed = []
        for i in range(6):
            draw, = g.streams("paired", "draw", TESTS=0, REPLAY=f"{SEED}:{i}")
            replayed.append(draw)
        shrinks = [g.variants("paired", d) for d in drawn]
        via = shrinks[2][0]
        final = g.variants("paired", via)[0]
        E.write(path, dict(seed=SEED, drawn=drawn, replayed=replayed, shrinks=shrinks, path=[via, final]))
    data = read(path)
    shrinks = data["shrinks"]
    same(m["inputs"].identifier(shrinks), SHRINKS, "typed shrink candidates")
    minimum = [0, 1, 1, 0, 0]
    same(data, dict(seed=SEED, drawn=DRAWS, replayed=DRAWS, shrinks=shrinks,
                    path=[shrinks[2][0], minimum]), "draws, replay and reduction")
    for i, item in enumerate(DRAWS):
        yield f"Draw{i}", "draw", g.Draw(*item)
    # Exercise a replay of the rejected deposit, the typed minimum on that
    # branch, and its adjacent accepted-payment case under the same layout.
    short = g.Draw(*minimum)
    yield "Replay2", "replay", g.Draw(*data["replayed"][2])
    yield "Reduced2", "reduction", short
    yield "Funded2", "neighbor", short._replace(boundary=2)


def directory(folder, names):
    require(folder.is_dir() and not folder.is_symlink(), f"bad evidence directory {folder}")
    same(sorted(p.name for p in folder.iterdir()), sorted(names), str(folder))


def persist(path, data, run):
    if run:
        E.write(path, data)
    same(read(path), data, str(path))


def case_files(key, origin, draw):
    m = readers()
    i = m["inputs"]
    oracle = m["predictions"].generated("paired", draw)
    answer, = oracle["allowed"]
    cpp = m["streams"].render("paired", draw)
    files = {"quote.cpp": cpp.encode(), "Wrong.lean": i.control("paired", answer).encode(),
             "spec.md": (i.HERE / "paired/spec.md").read_bytes()}
    claims = {}
    rules = ["Class.DefaultCtor.start", "Class.IntCall.invoke", "Class.Query.inspect",
             "Table.Introduction.liftWith", "Table.Operation.liftWith", "Together.provider", "Table.Destructor.sum"]
    if not oracle["committed"]:
        rules += ["Run.innerCall", "Table.Operation.returning"]
    required = ["Theseus." + i.AUTO + law for law in rules]
    for part in ["paired", "array", "lifetime"]:
        header = i.HEADERS[part]
        files[header] = (i.HERE / part / header).read_bytes()
        if part == "paired":
            continue
        model = part.title()
        files[model+"Model.lean"] = i.model("paired", part).encode()
        claims[model+"Model"] = dict(role="contract")
        claims[model+"Body"] = dict(role="body", name=part+"Provider", type=i.provider(part),
            requires=["Theseus."+i.CLASS+method for method in ("DefaultCtor", "IntCall", "Query")])
        required.extend(f"Transfer.{model}.{op}" for op in i.METHODS[part])
    claims.update(Caller=dict(role="client", name="caller", judgment="complete",
                              type=i.caller("paired", answer), requires=required),
                  Wrong=dict(role="control", expect=["case «quote.cpp:", f"{answer} = {answer+1}"]),
                  Link=dict(role="link", name="verified"), Safety=dict(role="safety", name="safe"),
                  Witness=dict(role="witness", name="reachable"))
    case = dict(id=key, family="paired", namespace="Transfer", source=origin, shape=i.pattern(cpp),
                spec="spec.md", answer=answer, oracle="prediction.json", groups=claims,
                header=["Library", "library", "pricing.hpp"], program=["Program", "program", "quote.cpp"])
    return case, files, dict(oracle, eligible=True, draw=draw, origin=origin)


def archive(work, engine, run):
    m = readers()
    providers = m["assist"].modules("paired")
    require(len(providers) == 23, "changed common provider count")
    cases, plans = [], {}
    base = work / "archive"
    for key, origin, draw in select(work, run):
        c, files, oracle = case_files(key, origin, draw)
        cases.append(c)
        src, dst = (base / name / key for name in ("sources", "proofs"))
        if run:
            src.mkdir(parents=True)
            dst.mkdir(parents=True)
        for name, payload in files.items():
            E.save_or_check(src / name, payload, run)
        persist(src / c["oracle"], oracle, run)
        directory(src, [*files, c["oracle"]])
        payloads = {k: v.encode() for k, v in m["attempt"].application("paired", c["answer"]).items()}
        require(not providers.keys() & payloads.keys(), "shadowed claim")
        plans[key] = {}
        for name, content in {**providers, **payloads}.items():
            E.save_or_check(dst / (name+".lean"), content, run)
            plans[key][name] = "contract" if name == "Caller" else "interactive"
    persist(base/"sources/cases.json", dict(round="paired-post-repair", cases=cases), run)
    persist(base/"proofs/plan.json", plans, run)
    directory(base, ["sources", "proofs"])
    plan = E.inventory(base)
    m["attempt"].validate(cases, plan)
    persist(work / "plan.json", dict(engine=E.engine_id(engine), **plan), run)
    return cases, plan


def products(out, group, result):
    stages = result["stages"]
    same(read(out / "stages.json"), stages, "proof stages")
    names = {"stages.json", out.name+".lean"}
    if group["role"] in {"header", "program"}:
        names.update({"quote.cpp", "pricing.hpp", "band_latch.hpp", "deposit.hpp"})
    elif group["role"] != "control":
        names.update({"Inspect.lean", "Inspect.olean"})
    if group["role"] != "control":
        names.add(out.name+".olean")
    for row in stages:
        names.update({row["stage"]+".log", row["stage"]+".rss"})
        if "heartbeat_profile" in row:
            names.add(row["stage"]+".json")
    directory(out, names)


def proofs(work, cases, info, run):
    env = E.environment() if run else None
    shared, rows = {}, {}
    for case in cases:
        key = case["id"]
        base = work / key
        if run:
            base.mkdir()
        rows[key] = {}
        for mod, group in info["attempt"]["groups"][key].items():
            # E.proof_files returns the graph in topological order.
            if mod in shared:
                same(dict(group, input=None), shared[mod], "different shared module")
                continue
            if mod not in PER_CASE:
                require(not set(group["closure"]) & PER_CASE, f"non-shared input to {mod}")
                shared[mod] = dict(group, input=None)
            local_env = env
            if run and key != cases[0]["id"]:
                # Each client only sees the declared closure. Never expose
                # unrelated translations or the implementation to the caller.
                paths = [str(work / cases[0]["id"] / d) for d in group["closure"] if d in shared]
                local_env = dict(env, LEAN_PATH=":".join([*paths, env["LEAN_PATH"]]))
            out = base / mod
            result = E.unit(out, mod, group, case, info, [], local_env)
            status = "matched control" if mod == "Wrong" else "pass"
            same(result["status"], status, f"{key}/{mod}")
            H.exit_codes(result["stages"], result)
            products(out, group, result)
            rows[key][mod] = [status, digest(out / "stages.json")]
            if run:
                print(key, mod, status, flush=True)
        want = PER_CASE | set(shared) if key == cases[0]["id"] else PER_CASE
        directory(base, want)
    same(len(shared), 26, "shared groups")
    return rows


def observations(work, cases, cli, run):
    obs = readers()["observations"]
    tools = {}
    for cc, name in (("gcc", "g++"), ("clang", "clang++-22")):
        path = shutil.which(name)
        require(path, f"missing compiler {name}")
        tools[cc] = str(Path(path).absolute())
    folder = work / "observations"
    if run:
        (folder / "cases").mkdir(parents=True)
        shutil.copy2(cli, folder / "theseus")
    same(digest(folder / "theseus"), digest(cli), "native importer")
    versions = obs.toolchain(folder, tools, run)
    rows = []
    for c in cases:
        key = c["id"]
        base = work / "archive/sources" / key
        result = obs.assess(folder / "cases" / key, base, c, tools, run)
        require(result["complete"], f"{key}: {result['failures']}")
        rows.append(result)
    directory(folder / "cases", [c["id"] for c in cases])
    directory(folder, ["cases", "theseus", "gcc.json", "clang.json"])
    persist(work / "observations.json", dict(versions=versions, records=rows), run)
    return rows


def campaign(work, source, cli, run):
    if run:
        require(source == E.ROOT and cli == E.CLI, "wrong engine")
        work.mkdir()
    require(not work.is_symlink() and work.is_dir(), "missing or indirect evidence")
    require(work.resolve() not in [H.PROJECT, *H.PROJECT.parents], "evidence contains validator sources")
    if not run:
        require(not any(p.is_symlink() for p in work.rglob("*")), "indirect evidence")
    engine = H.engine(source, cli)
    cases, plan = archive(work, engine, run)
    native = observations(work, cases, cli, run)
    info = dict(attempt=plan, traversal=H.traversal(source))
    rows = proofs(work, cases, info, run)
    same(digest(work / "Replay2/Program/Program.lean"), digest(work / "Draw2/Program/Program.lean"),
         "replayed translation")
    require(all(rows["Draw2"][m] != rows["Replay2"][m] for m in PER_CASE),
            "reused proof ledger for the explicit replay")
    logs = {r["case"]: r["stages"] for r in native}
    require(logs["Draw2"] != logs["Replay2"], "reused observation ledger for the explicit replay")
    generated = read(work / "draws.json")
    totals = dict(seed=SEED, drawn=len(generated["drawn"]), generator_replays=len(generated["replayed"]),
                  candidates=sum(map(len, generated["shrinks"])), clients=len(cases),
                  early=sum(c["answer"] < 10 for c in cases), controls=len(rows),
                  modules=sum(map(len, rows.values())),
                  providers=sum(g["role"] == "body" for g in plan["groups"]["Draw0"].values()),
                  native=sum(len(r["native"]) for r in native), searches=len(native))
    same(totals, EXPECTED, "paired denominator")
    same(E.engine_id(H.engine(source, cli)), E.engine_id(engine), "engine drift")
    persist(work / "summary.json", dict(totals=totals, proofs=rows, plan=digest(work / "plan.json"),
            observations=digest(work / "observations.json"), draws=digest(work / "draws.json")), run)
    directory(work, [*rows, "archive", "draws.json", "plan.json", "observations", "observations.json", "summary.json"])
    return totals


def check(work, source, cli):
    return campaign(work, source, cli, False)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("run", "check"))
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    print(json.dumps(campaign(args.work.absolute(), E.ROOT, E.CLI, args.mode == "run"), sort_keys=True))

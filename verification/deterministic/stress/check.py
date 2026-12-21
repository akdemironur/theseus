"""Read-only receipt check for pinned public development samples. No process launch."""
import argparse
from hashlib import sha256
import importlib.util
import json
import math
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CHAIN = (ROOT / "lean-toolchain").read_text().strip()
LEAN = Path.home() / ".elan/toolchains" / CHAIN.replace("/", "--").replace(":", "---") / "bin/lean"
CLI = ROOT / ".lake/build/bin/theseus"
QUEUE = "f36c2448a96698be116bd9649886ee2bb3edadf1bb3ad1b8a7c29200c336ea6e"
# Frozen Library.lean and Program.lean byte hashes for the observed Clang 22
# translations, separate from the hashes recorded by each runner.
NATIVE = {
    ("calls", 1, "lazy"): (QUEUE, "5f3cf5a8df1ae282ab929211f759beb843fd690b4e818a0f8b8ec18255e4366c"),
    ("calls", 2, "lazy"): (QUEUE, "c34d57590cc088717a5a01613ffa562b1797ff38b685564de8887802e471153d"),
    ("calls", 4, "lazy"): (QUEUE, "f5ba38ada48ef226afea73290b398d4a5e25101027d430b462ffa71c0e15ba65"),
    ("calls", 8, "lazy"): (QUEUE, "15157aed09b6112eb3767a24300a873cdb3209c3d74d6f9a6245c0413f535e07"),
    ("calls", 16, "lazy"): (QUEUE, "949b55be2c9161cf10df74138885517e921624b968d1db25ea090a7e55db1683"),
    ("live", 1, "lazy"): (QUEUE, "a9fd1d0f004a33a150da3b3c0d27b5c7b8134d1b14fef640d7c1736ae0b9f78e"),
    ("live", 2, "lazy"): (QUEUE, "1d1c71b015773d07462a05216136c932843daaf10da3fbf05056fb8f615b6fb4"),
    ("live", 4, "lazy"): (QUEUE, "7fd47a7efe314bf5369ccd1f5dfa178b5e1ff665c1d9c6bfa9ecdb0c4c24d793"),
    ("live", 8, "lazy"): (QUEUE, "a2876b5ea6a44c6a51bf5cbe34577fade254546f832bda580a62b5481891a5d2"),
    ("live", 16, "lazy"): (QUEUE, "98a820a55ed9616fcb2fcd0a4546b21ed2bb28b24476cd952a35a935a505334b"),
    ("branches", 1, "lazy"): ("aca8e8c9ad191fefbad320612d867d474c95ce7b5f9f174d99786ba48bbfbfac",
                              "687262233b899a1ebb8433afe671c9a8f5542f88f9d471505d3300c52e716369"),
    ("branches", 2, "lazy"): ("813bee78babad85d2e04f2a25afc03a0231e4c0f8f551b2fe9f49e3b71f7a47c",
                              "b25bdea7ab0667408864ebf7fa7f212b9937efbb9fac39fa016050bc1fbe863a"),
    ("branches", 4, "lazy"): ("7e10f1e93da7fdda9be9adf739e09c12a2cebcfa986150f6095faa1382218401",
                              "b6adb44ffa3591a558dacec94936d61331e44bfa23247544e5c1893fde962170"),
    ("branches", 8, "lazy"): ("f633ae3ad29ad57ae3e49c0d8ed878b9507694820a0a33ef21343926990764e7",
                              "b843c14ed63eff5fe7c9e904f3d412348c2f8866b91f4b30e1f3500967b2733d"),
    ("branches", 16, "lazy"): ("6cd0207661f49fb7d24fd1fa7452273799fdceb6c06024a36d128de25927753c",
                               "f0439f7cf243f829207d7c66cc7e06d3eff9955a0b5d339f164e795107b748de"),
    ("prefix", 1, "eager"): ("befe033befedeacb5c1deb92995a170caacc9c595643daaedf63bc5c94b55c40",
                             "83deec020f9a79e916bd991f4102d048c431b312f91edc301136291a5c283925"),
    ("prefix", 2, "lazy"): ("67ec557706ddfdca77b7187e7241679a650c40c3132f2299d20b2e9d0489a711",
                            "189be9c05c7143774ed2f87d95cd5211ee00d0e67858cfb8a3122509157dde43"),
    ("prefix", 4, "lazy"): ("33966c3cacbb7149a8bdb999d695439a7422ce95fc8d1aef4fa86a2b293f0c05",
                            "c2b7f3c2cff1d8b985e928bd4d504d31b15e565151871355d1e136946250a5c1"),
    ("prefix", 8, "lazy"): ("4a1d728b7c393b61b57218fb8528139150254bf64584547389ec31c24e37f0cc",
                            "9d2192dd1d9dd2d95a24df1c3b264805973ec2fe51d3a5cb6d4d47ce5c6ae6e3"),
    ("prefix", 16, "lazy"): ("2ac630cec9e8914f11cec7c2508c599ceae50e3d05c0f5eb2d03175ff3419b2a",
                             "11e982c13e5b76c23353ead741cd8c8c737423e4383f88861d7c2d541ad92f61"),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def encode(data):
    return (json.dumps(data, sort_keys=True, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()


def inventory(out):
    data = {}
    for path in out.rglob("*"):
        require(not path.is_symlink() and (path.is_file() or path.is_dir()), "unsafe inventory")
        if path.is_file():
            data[path.relative_to(out).as_posix()] = path.read_bytes()
    return data


def schedule(out, header, branch):
    here = ["/usr/bin/env", "-C", str(out)]
    for mod, source, flags in (("Library", header, ["--library"]), ("Program", "case.cpp", ["--link", header])):
        cmd = here + [str(CLI), "import", source, mod + ".lean", "--name", "Stress." + mod.lower(), *flags]
        yield "import-" + mod, cmd + ["--write"], mod + ".lean"
        yield ("freshness-" if branch else "check-") + mod, cmd, None
    base = here + [str(LEAN), "-j1", "-DmaxHeartbeats=25000000", "-R", str(out)]
    names = {"Library": "header", "Caller": "adapter"} if branch else {}
    modules = ["Library", "Program", "Proof"] + (["Caller"] if branch else []) + ["Link", "Witness", "Audit"]
    for mod in modules:
        name = names.get(mod, mod.lower())
        opts = [] if name not in ("proof", "adapter", "link") else [
            "--profile", "-Dtrace.profiler=true", "-Dtrace.profiler.useHeartbeats=true",
            "-Dtrace.profiler.threshold=100000", f"-Dtrace.profiler.output={out}/{name}.json"]
        yield name, base + opts + ["-o", mod + ".olean", mod + ".lean"], mod + ".olean"
    yield "control" if branch else "wrong", base + ["Wrong.lean"], None


def wrong(axis, log, source):
    # Match the actual sole diagnostic and its failed equality or mismatched type.
    if axis == "prefix":
        expected = ("Wrong.lean:4:64: error: Type mismatch\n  linked.left\nhas type\n"
                    "  VerifiedMain program (fun x => x = 24) fun x => False\nbut is expected to have type\n"
                    "  VerifiedMain program (fun x => x = 25) fun x => False\n")
    elif axis == "branches":
        expected = ("Wrong.lean:8:53: error: unsolved goals\ncase «case.cpp:5:10»\n"
                    "spec : ∀ (x : Int), Fits x → RefSpec program \"adjust\" x "
                    "(if x < 1 then x + 1 else x) (if x < 1 then x + 1 else x)\n⊢ Int.ofNat 1 = Int.ofNat 2\n")
    else:
        # The terminal instruction moves with each push or scalar declaration.
        end = "answer]" if axis == "calls" else "read]"
        sites = [(n, line.index(end)) for n, line in enumerate(source.splitlines(), 1)
                 if line.startswith("  queue_plan spec [") and line.endswith(", " + end)]
        require(len(sites) == 1, "queue diagnostic site")
        line, col = sites[0]
        lhs = "23" if axis == "calls" else (
            'Applications.Bounded.getValue.write { id := "d9", root := 2, base := 1, size := 16 }.size [] 23')
        expected = (f"Wrong.lean:{line}:{col}: error: queue plan has a wrong result\n"
                    f"V : View\nspec : Spec program V\n⊢ {lhs} = 24\n")
    require(log == expected, "unexpected wrong-result diagnostic")


def sampled(trace):
    """Recount framework_stress.profile_units on the same bytes we hashed."""
    def column(table, field):
        data, size = table[field], table["length"]
        require(type(data) is list and type(size) is int and len(data) == size, "profile column")
        return data

    def at(data, index):
        require(type(index) is int and 0 <= index < len(data), "profile index")
        return data[index]

    total = 0
    threads = json.loads(trace)["threads"]
    require(type(threads) is list, "profile threads")
    for thread in threads:
        strings = thread["stringArray"]
        require(type(strings) is list and all(type(s) is str for s in strings), "profile labels")
        functions = column(thread["frameTable"], "func")
        names = column(thread["funcTable"], "name")
        stack, samples = thread["stackTable"], thread["samples"]
        # A sample is charged once if any frame on its path is eligible.
        charged = []
        for frame, parent in zip(column(stack, "frame"), column(stack, "prefix"), strict=True):
            label = at(strings, at(names, at(functions, frame)))
            ancestor = parent is not None and at(charged, parent)
            charged.append(ancestor or label.startswith(("Elab.async", "Elab.definition.value")))
        for index, weight in zip(column(samples, "stack"), column(samples, "weight"), strict=True):
            require(type(weight) in (float, int) and weight >= 0 and math.isfinite(weight), "profile weight")
            if at(charged, index):
                total += weight
    require(total > 0, "empty sampled heartbeat profile")
    return total / 1e6


def expected(args):
    axis, n, arm = key = (args.axis, args.size, args.arm)
    require(type(n) is int and key in NATIVE, "unsupported sample")
    family = "queue" if axis in ("calls", "live") else axis
    branch = axis == "branches"
    # Import only our workspace generator. Never load code from a receipt.
    spec = importlib.util.spec_from_file_location("generator", HERE / family / "fixtures.py")
    f = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(f)
    gen = f.setup()
    book = f.catalog(gen)
    require(args.catalog.read_bytes() == encode(book), "catalog mismatch")
    recipe, src = f.fixture(gen, n, arm) if branch else f.fixture(gen, axis, n, arm)
    require(book["entries"].count(recipe) == 1 and recipe["case"] == f"stress-{axis}-{n:02}"
            and recipe["arm"] == arm, "wrong recipe")
    out = args.out.resolve()
    paths = [ROOT / ".lake/build/lib/lean"] + [ROOT / ".lake/packages" / p / ".lake/build/lib/lean"
                                             for p in ("iris/Iris", "Qq", "batteries")]
    if branch:
        paths = [paths[2], paths[3], paths[1], paths[0], LEAN.parents[1] / "lib/lean"]
    env = dict(CLANGXX="clang++-22", ELAN_TOOLCHAIN=CHAIN, LEAN_NUM_THREADS="1",
               LEAN_PATH=":".join(map(str, [out, *paths])), TMPDIR=str(out))
    anchors = {name: text.encode() for name, text in src.items()}
    modules = {}
    if axis == "prefix":
        modules = {"CompositionMode": ROOT / "tests/framework/lifetime/CompositionMode.lean",
                   "tests/framework/KernelDeps": ROOT / "tests/framework/KernelDeps.lean"}
    if arm == "lazy":
        name = "BranchPlan" if branch else family.title() + "Plan"
        modules[name] = HERE / family / (name + ".lean")
    support = {}
    for mod, source in modules.items():
        path = args.support.resolve() / (mod + ".olean")
        require(path.is_file() and not path.is_symlink(), "missing support " + mod)
        anchors[mod + ".olean"] = path.read_bytes()
        support[mod] = dict(path=str(path), source=f.digest(source), object=digest(anchors[mod + ".olean"]))
    anchors["input.json"] = encode(dict(recipe=recipe, catalog=digest(encode(book)), env=env,
        lean=str(LEAN), executable=f.digest(LEAN), cli=f.digest(CLI),
        support=support if axis == "prefix" else next(iter(support.values()))))
    header, = [k for k in src if k.endswith(".hpp")]
    return key, gen, anchors, recipe, header, list(schedule(out, header, branch))


def _validate(files, expectation, stopped):
    key, gen, anchors, recipe, header, jobs = expectation
    axis, _, arm = key
    needed = set(anchors) | {"stages.json"}
    if stopped:
        jobs = jobs[:1 + next(i for i, (name, _, _) in enumerate(jobs) if name == "proof")]
    else:
        needed.add("summary.json")
    for name, data in anchors.items():
        require(files.get(name) == data, "changed input " + name)
    rows = json.loads(files["stages.json"])
    require(len(rows) == len(jobs) and files["stages.json"] == encode(rows), "stage inventory")
    for row, (name, cmd, artifact) in zip(rows, jobs, strict=True):
        needed.update([name + ".log", name + ".rss"])
        log = files[name + ".log"].decode()
        failure = name in ("wrong", "control")
        require(row["stage"] == name and row["command"] == cmd, "wrong stage or command " + name)
        if stopped and name == "proof":
            # A logged timeout following both successful translations and compiles.
            # Forbid artifacts, unrelated Lean diagnostics and later stages.
            require(set(files) == needed and not files["proof.rss"], "unexpected stopped payload")
            require(type(row["wall_s"]) is float and math.isfinite(row["wall_s"])
                    and row["wall_s"] >= gen.M.SECONDS == 240, "proof cutoff")
            expected_stop = dict(stage="proof", command=cmd, timeout=True, returncode=-9,
                                 log=digest(files["proof.log"]), peak_kib=None,
                                 wall_s=row["wall_s"], self_seconds={})
            require(encode(row) == encode(expected_stop) and "error:" not in log, "proof stop")
            return dict(case=recipe["case"], arm=arm, stages=digest(files["stages.json"]),
                        receipt=False, replay=False, acceptance=False, status="proof-timeout")
        require(row["timeout"] is False and type(row["returncode"]) is int
                and row["returncode"] == int(failure), "stage status " + name)
        require(row["log"] == digest(log.encode()) and (failure or "error:" not in log), "stage log " + name)
        rss = ("Command exited with non-zero status 1\n" if failure else "") + str(row["peak_kib"]) + "\n"
        require(type(row["peak_kib"]) is int and row["peak_kib"] > 0 and files[name + ".rss"] == rss.encode()
                and type(row["wall_s"]) is float and row["wall_s"] > 0, "incomplete record " + name)
        fields = set("stage command timeout returncode log peak_kib wall_s".split())
        if artifact:
            needed.add(artifact)
            fields.update(["bytes", "artifact"])
            data = files[artifact]
            require(data and row["artifact"] == digest(data) and row["bytes"] == len(data), "artifact " + name)
        if name.startswith(("import-", "freshness-", "check-")):
            mod = name.split("-")[1]
            deps = [header] if mod == "Library" else ["case.cpp", header]
            data = files[mod + ".lean"]
            require(log == f"Checked {deps[0]} as Stress.{mod.lower()} in {mod}.lean\n", "translation log")
            markers = re.findall(r"^-- (\S+) SHA256 (\w+)$", data.decode(), re.M)
            require(markers[1:] == [(dep, digest(files[dep])) for dep in deps], "source or include hash")
            require(digest(data) == NATIVE[key][mod == "Program"], "native translation")
            if axis != "branches" or not name.startswith("import-"):
                fields.add("native")
                require(row["native"] == gen.size(mod + ".lean", data.decode()), "native metadata")
        elif name in ("proof", "adapter", "link"):
            needed.add(name + ".json")
            fields.update(["sampled_hb", "self_seconds", "heartbeat_profile"])
            trace = files[name + ".json"]
            require(row["heartbeat_profile"] == digest(trace), "profile bytes")
            require(encode(row["sampled_hb"]) == encode(sampled(trace)), "sampled heartbeats " + name)
            times = gen.M.profile(log)["self_seconds"]
            require(times and all(t >= 0 for t in times.values())
                    and encode(row["self_seconds"]) == encode(times), "profile self times " + name)
        elif name == "audit":
            fields.add("roots")
            names = re.findall(r"^'Stress\.(\w+)' depends on axioms: \[.+\]$", log, re.M)
            require(len(log.splitlines()) == len(names) and row["roots"] == names == recipe["roots"], "roots")
            gen.check_axioms(anchors["Audit.lean"].decode(), log, "Stress")
            if axis != "branches":
                fields.add("removedRootRejected")
                require(row["removedRootRejected"] is True, "missing-root control")
        elif failure:
            wrong(axis, log, anchors["Wrong.lean"].decode())
        require(set(row) == fields, "unexpected evidence fields " + name)
    require(set(files) == needed, "file inventory")
    summary = dict(case=recipe["case"], arm=arm, stages=digest(files["stages.json"]),
                   primary=next(row for row in rows if row["stage"] == "proof"),
                   missingRootRejected=True, wrongResultRejected=True, replay=False, acceptance=False)
    if axis == "prefix":
        summary["wrongOrderRejected"] = True
    require(files["summary.json"] == encode(summary), "summary mismatch")
    return dict(case=recipe["case"], arm=arm, stages=summary["stages"], roots=recipe["roots"],
                receipt=True, replay=False, acceptance=False)


def validate(files, expectation):
    return _validate(files, expectation, False)


def timeout(files, expectation):
    return _validate(files, expectation, True)


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("axis", choices=["calls", "live", "branches", "prefix"])
    parser.add_argument("size", type=int)
    parser.add_argument("arm", choices=["eager", "lazy"])
    parser.add_argument("--support", type=Path, required=True)
    return parser.parse_args()


if __name__ == "__main__":
    args = arguments()
    try:
        expectation = expected(args)
        print(json.dumps(validate(inventory(args.out.resolve()), expectation), sort_keys=True))
    except (ValueError, OSError, KeyError, TypeError, AttributeError, OverflowError) as ex:
        raise SystemExit(f"receipt rejected: {ex}") from ex

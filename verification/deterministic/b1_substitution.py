"""Two distinct serial base comparisons, with no launcher or acceptance decision.

Called by a trusted controller after coverage.check. The first command names
the group in the common resolver. The entire subordinate plan is regenerated.
"""
import os
from pathlib import Path
import re
import runpy
import sys
import time

BASE = Path("verification/deterministic")
SELF = BASE / "b1_substitution.py"
sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_packages as pkg
import b1_consumers as consumers
from b1_packages import c, coverage, digest, key, need, same, w

SCHEMA = "theseus.b1-substitution/1"
SUITE = Path("tests/framework")
PAIR = SUITE / "pair"
CLIENT = SUITE / "clients"
SUB, COM = "substitution", "composition"
TARGETS = {SUB: ["A"], COM: ["A", "B", "Both"]}
CASES = {SUB: ["api-a", "candidate"], COM: ["api-a", "api-b", "combined"]}
ARMS = {SUB: ["direct", "manual-realization", "checked-match"],
        COM: ["prefix-rebuild", "public-realization"]}
CONTROLS = {SUB: ["proof:stronger-pre", "proof:weaker-post", "proof:cost-drift", "selection:stale-body"],
            COM: ["link:collision", "link:missing-header", "proof:broken-guarantee@api-b", "audit:producer-leak"]}
CHARGE = {SUB: ["contract-implications", "realization-laws", "reselection"],
          COM: ["public-records", "provider-links", "include-order-map"]}
METER = {SUB: ("substitution-cost/count.py", "substitution-cost/inputs.sha256"),
         COM: ("route_costs.py", "routes.sha256")}
OWNER = "examples/deterministic/b/owner.hpp"
OVERLAY = PAIR / "bad-owner/owner.hpp"

# Explicit review barriers. Never read module names, import roots or controls
# from a supplied run. Add the reviewed public sources and roots here together.
FAMILIES = {
    "A": "CompareAPrivate CompareAManual CompareAMatch CompareObservable CompareAResults CompareAAudit",
    "B": "CompareOwnerManual CompareObservable CompareOwnerResults CompareOwnerAudit",
    "mutant": "BadOwnerWitness BadOwnerBinding BadOwnerReject BadOwnerAudit",
}
REVIEWED = {
    "tests/framework/pair/CompareAPrivate.lean": "ed524b37f8c74f87af9a35563998d6a2bae517fb4e4eea6a7dad4e37878b4d57",
    "tests/framework/pair/CompareAManual.lean": "c56efbb9fe1ce9846b3dcaae655eaee260c2a7e246f84a72e4c99071af0e2d38",
    "tests/framework/pair/CompareAMatch.lean": "d02d262707fbac07374d45f21c0d73cb23a5e693d76546fa1838455b0bfb376c",
    "tests/framework/pair/CompareObservable.lean": "bc79684abc3f0edeec49c72cb71ceeb547748300dfafa1c18ccc9c2422375cec",
    "tests/framework/pair/CompareAResults.lean": "cff63de9da614ab88cbe773b2644f478abb3fb351ea4ca1c8c7868b8a4ba6c96",
    "tests/framework/pair/CompareAAudit.lean": "b0f795bdc63eaf98d2f35ef82b50aff2ffcda821cfc361ebfb068a28b5309df5",
    "tests/framework/pair/CompareOwnerManual.lean": "614aa700f6812c0b99556d95be40d7e5ec8a566a04eed5a8b600c11a90065eb3",
    "tests/framework/pair/CompareOwnerResults.lean": "07e6f4a9eb068b7fc1904d1c2bac49b839712d0a76efa7df3bdcfcf6f4a9c91c",
    "tests/framework/pair/CompareOwnerAudit.lean": "67bd8b115bb9534864465fbf726bbf70f3709689c4a6b412f7bffe50fc6390dd",
    "tests/framework/pair/BadOwnerAudit.lean": "347bfe3eedc7b48c0f6d4b9da80b65815ac63b7c0463d7db24c38f29bdbefce7",
    "tests/framework/pair/BadOwnerBinding.lean": "d382505214120801bb721865219811469939a4882a29f2defc0d520deef9610d",
    "tests/framework/pair/BadOwnerReject.lean": "530465debcd1fe9618be8257f66606939449edf8a5bd647530d7b8bf4934be19",
    "tests/framework/pair/BadOwnerWitness.lean": "1abe67535e6fad016aecf9d6c1823d9d798572c11803006c77235cb276ff73cf",
    "tests/framework/pair/bad-owner/owner.hpp": "378410f465ffef638519ac5fdb8b162429f5cdac051b92d303f90e7036b82ff6",
}
MUTANT_ROOTS = {
    "BadOwnerWitness": ["Owner.Bad." + n for n in
                        "transferred recovered contradicts transferRejected recoveryRejected incompatible".split()],
    "BadOwnerBinding": ["Owner.Bad." + n for n in
                        "declarations selection exactEdit callers linked wrong stale".split()],
    "BadOwnerReject": ["Owner.Bad." + n for n in
                       ("linkedTransfer linkedRecovery install coverage transferPath occupiedReceiver recoveryPath "
                        "transferStart recoveryStart transferFalse recoveryFalse publicFailure").split()],
}
NOTICES = {}       # additional module -> exact duplicate occurrence triples


def group(slots):
    row = slots[0]["row"]
    need(row in TARGETS, "unexpected comparison")
    same([[s[k] for k in ("row", "protocol", "case", "arm", "trial", "output", "lane")] for s in slots],
         [[row, "compare", case, arm, 1, "first", "serial"] for case in CASES[row] for arm in ARMS[row]],
         "base comparison")
    matrix = coverage.policies()[1]
    spec, = [r for r in matrix["rows"] if r["id"] == row]
    same([spec["phase"], spec["controls"], spec["charge"], spec["replay"]],
         [8, CONTROLS[row], CHARGE[row], ["provider", "client", "link", "adequacy", "witness"]],
         "comparison obligations")
    same(slots, list(coverage.slots(dict(matrix, rows=[spec]), [])), "reviewed slots")
    return ["slot/" + s["slot"] for s in slots]


def routes(slots, job, actual):
    keys = group(slots[:6])
    same(job["keys"], keys, "comparison owner")
    wave = actual[keys[0]]["wave"]
    for i, k in enumerate(keys):
        same([actual[k][n] for n in ("kind", "wave", "ordinal", "output", "command")],
             ["driver", wave, i, job["output"], key(job)], "comparison route")
    if len(slots) > 6:
        row = slots[0]["row"]
        matrix = coverage.policies()[1]
        spec, = [r for r in matrix["rows"] if r["id"] == row]
        same(slots, list(coverage.slots(dict(matrix, rows=[spec]), [row])), "independent trials")
        for s in slots[6:]:
            extra = actual["slot/" + s["slot"]]
            need(s["lane"] == "serial" and extra["ordinal"] == 0 and wave < extra["wave"],
                 "paired trials must run separately")
            wave = extra["wave"]


def registration(row):
    manifests = {f.stem for tag, _, groups in extensions(row) if tag in ("A", "B", "mutant")
                 for _, _, f in modules(groups) if not f.name.startswith("CompareCountdown")}
    planned = {m for family in (["A"] if row == SUB else FAMILIES) for m in FAMILIES[family].split()}
    same(sorted(manifests), sorted(planned), "reviewed modules")
    for family in (["A"] if row == SUB else ["A", "B", "mutant"]):
        files = [PAIR / (m + ".lean") for m in FAMILIES[family].split()]
        if family == "mutant":
            need(files and (set(MUTANT_ROOTS) | {"BadOwnerAudit"}) == set(FAMILIES[family].split())
                 and all(MUTANT_ROOTS.values()), "unreviewed broken-provider theorem")
            files.append(OVERLAY)
        for f in files:
            need(str(f) in REVIEWED, "unreviewed " + str(f))
            same(digest(w.ROOT / f), REVIEWED[str(f)], "reviewed comparison input " + str(f))


def extensions(row):
    """Flat modules per isolated proof directory. Keep comparison observations downstream."""
    yield "A", "A", [(PAIR, "method", "CompareCountdownRule CompareCountdownSearch "
                        "CompareAPrivate CompareAManual CompareAMatch"),
                      (PAIR, "observation", "CompareObservable CompareAResults CompareAAudit")]
    if row == SUB:
        yield "C", "A", [(PAIR, "method", "CompareCountdownRule CompareCountdownSearch EqualBindings "
                           "EqualProvider EqualLifetime EqualLink CompareCountdownPrivate CompareCountdownDirect "
                           "CompareCountdownManual CompareCountdownMatch CompareCountdownLink CompareCountdownControls"),
                          (PAIR, "witness", "EqualWitness"),
                          (PAIR, "observation", "EqualResults EqualAudit CompareCountdownResults CompareCountdownAudit")]
    else:
        yield "B", "B", [(PAIR, "method", "CompareOwnerManual"),
                          (PAIR, "observation", "CompareObservable CompareOwnerResults CompareOwnerAudit")]
        yield "mutant", "B", [(PAIR, "witness", "BadOwnerWitness"), (PAIR, "control", "BadOwnerBinding"),
                                  (PAIR, "observation", "BadOwnerReject BadOwnerAudit")]
        yield "shift", "Both", [(SUITE / "shift", "method", "DirectA DirectB PrefixBinding Stable "
                                  "StableControls GeneralA GeneralB ShiftClients ShiftRoutes"),
                                 (SUITE / "shift", "observation", "ShiftResults ShiftAudit")]
        yield "scope", "Both", [(CLIENT, "control", "PackageRogue PackageRejected")]


def units(family):
    if family == "C":
        for unit, stem in zip(c.recipe("A")["translations"][:3], ("A", "Step", "Refuse"), strict=True):
            includes = [unit["includes"][0], str(PAIR / "equal")]
            headers = [unit["headers"][0], includes[-1] + "/accumulator.hpp", unit["headers"][2]]
            yield dict(unit, mod="Equal" + stem, decl="Pair.equal" + stem, includes=includes, headers=headers)
        # Only the stale-header negative in EqualResults needs this extra client.
        client, = [t for t in c.recipe("Both")["translations"] if t["mod"] == "ClientBA"]
        yield client
    if family == "mutant":
        for unit, stem in zip(c.recipe("B")["translations"], ("OwnerB", "TransferB", "RecoverB"), strict=True):
            yield dict(unit, mod="Bad" + stem, decl="Pair.bad" + stem)


def modules(groups):
    for directory, role, names in groups:
        for m in names.split():
            yield m, role, directory / (m + ".lean")


def source_files(row):
    """Return the application source union. Engine and meter inputs are separate."""
    files = {Path(p) for n in TARGETS[row] for p in c.sources(c.recipe(n))}
    for family, _, groups in extensions(row):
        files.update(f for _, _, f in modules(groups))
        files.update(Path(f) for unit in units(family) for f in c.inputs(unit))
    if row == COM:
        files.update([OVERLAY, Path(w.CONTROLS)])
    return files


def inputs(row):
    registration(row)
    need(w.ROOT == Path.cwd() == c.ROOT and Path(__file__).resolve() == w.ROOT / SELF
         and Path(pkg.__file__).resolve() == w.ROOT / pkg.SELF and Path(w.__file__).resolve() == w.ROOT / w.SELF
         and Path(c.__file__).resolve() == w.ROOT / w.AUDIT / "check.py",
         "install reviewed adapter at its public source path")
    meter, pins = [BASE / "pair" / p for p in METER[row]]
    files = {SELF, consumers.SELF, pkg.SELF, pkg.sdk.SELF, w.SELF, BASE / "b1_coverage.py", BASE / "b1_order.py",
             *(w.AUDIT / (p + ".py") for p in ("check", "occurrences", "bad_supply", "projected", "relink")),
             *(Path(p) for p in c.PINS), *source_files(row), meter, pins, Path("scripts/framework_measure.py"),
             *(Path(m.replace(".", "/") + ".lean") for m in c.TOOLS),
             *(BASE / "packages" / (n + ".json") for n in [*TARGETS[row], "Both"])}
    for line in (w.ROOT / pins).read_text().splitlines():
        pin, path = line.split("  ")
        same(digest(w.ROOT / path), pin, "comparison price pin " + path)
        files.add(Path(path))
    return sorted(files)


def frozen(src, row):
    for f in inputs(row):
        same(digest(w.ROOT / f), src["files"][str(f)]["sha256"], "comparison input " + str(f))


def build(data, target):
    return data / ("check-pair" if target == "Both" else "check-" + target)


def steps(folder, row):
    data = folder / "data"
    env = w.environment()
    roots = c.search_roots(c.default_prefix())
    chosen = (["create-A", "install-A", "verify-A"] if row == SUB else
              ["create-A", "create-B", "create-Both", "install-A", "verify-A", "install-B", "verify-B",
               "pair-A", "pair-B", "pair-Both", "verify-Both", "tool", "install-tests"])
    plan = {s["name"]: s for s in w.commands(data, roots)}
    for name in chosen:
        spec = plan[name]
        yield dict(name=name, cwd=str(w.ROOT), argv=spec["argv"], env=dict(env, **spec["env"]))
    for tag, target, groups in extensions(row):
        here, base = data / ("extra-" + tag.lower()), build(data, target)
        src = here / "overlay" if tag == "mutant" else w.ROOT
        paths = [here / "objects", here / "native", base / "proofs", base / "native"]
        all_paths = [*paths, here / "witness", base / "witness"]
        names = []

        def child(name, args, visible, cwd=w.ROOT):
            search = os.pathsep.join(map(str, [*visible, *roots]))
            return dict(name=tag + "-" + name, cwd=str(cwd), argv=list(map(str, args)), env=dict(env, LEAN_PATH=search))

        # The importer itself calls lake env lean --stdin. In the minimal
        # mutant project it needs the original five support roots on both passes.
        for unit in units(tag):
            mod = unit["mod"]
            f = here / "native" / (mod + ".lean")
            for role, job, cmd, args, _, _ in c.schedule([dict(parts=[], translations=[unit])], True):
                if role in ("write", "check"):
                    args[2] = str(f)
                    yield child(job, [cmd, *args], [], src)
                else:
                    names.append(mod)
                    yield child(job, ["lean", "-j1", "-DElab.async=false", "-R", f.parent,
                                      "-o", f.with_suffix(".olean"), f], [])
        for mod, role, f in modules(groups):
            names.append(mod)
            dest = here / ("witness" if role == "witness" else "objects")
            visible = ([here / "native", here / "witness"] if role == "witness" else
                       all_paths if role == "observation" else paths)
            yield child(mod, ["lean", "-j1", "-DElab.async=false", "-R", f.parent,
                              "-o", dest / (mod + ".olean"), f], visible)
        need(len(names) == len(set(names)) and names, "invalid extension " + tag)
        yield child("replay", ["leanchecker", "-v", *names], all_paths)
    yield dict(name="meter", cwd=str(w.ROOT), argv=[sys.executable, "-IB", str(BASE / "pair" / METER[row][0])], env=env)


def bind(root, src, slots, fresh=False):
    keys = group(slots)
    row = slots[0]["row"]
    frozen(src, row)
    need(root.is_absolute() and root.resolve() == root and not root.is_relative_to(w.ROOT)
         and not set(":\r\n\\").intersection(str(root)), "external comparison output")
    output = row + "-" + key(keys)
    folder = root / output
    need(not fresh or not os.path.lexists(folder), "reused comparison directory")
    primary = next(steps(folder, row))
    obligations = [dict(policy=key(s), lane=s["lane"], revision=src["commit"]) for s in slots]
    return dict(keys=keys, lane="serial", revision=src["commit"], policy=key(obligations), condition=None,
                output=output, env=primary["env"], argv=primary["argv"])


def approved(release, snapshot, plan, review, pin, root):
    """Reject stale bindings in either group, including a resealed substituted command."""
    actual = dict(coverage.check(release, snapshot, plan, review, pin)["final"])
    lock = coverage.read(review, pin)
    src = coverage.read(snapshot, lock["snapshot"])["source"]
    matrix = coverage.policies()[1]
    groups = {}
    for row in TARGETS:
        spec, = [r for r in matrix["rows"] if r["id"] == row]
        slots = list(coverage.slots(dict(matrix, rows=[spec]), [row] if row in lock["decisions"] else []))
        job = bind(root, src, slots[:6])
        routes(slots, job, actual)
        groups[row] = (slots[:6], job)
    return src, groups


def overlay():
    # Keep paths and ABI unmodified. No proof compiled against the original B
    # can receive refutation credit just by predicting a different history.
    b, transfer, recover = c.recipe("B")["translations"]
    same(c.inputs(transfer), ["examples/deterministic/transfer.cpp", OWNER], "rejected client inputs")
    same(c.inputs(recover), ["examples/deterministic/recover.cpp", OWNER], "rejected recovery inputs")
    same(c.inputs(b), [OWNER], "B provider")
    before, after = [(w.ROOT / f).read_bytes().splitlines(keepends=True) for f in (OWNER, OVERLAY)]
    same(len(before), len(after), "owner line count")
    same([i for i, (x, y) in enumerate(zip(before, after, strict=True), 1) if x != y], [20], "affected body")
    need(after[19].strip() == b"return false;", "incorrect B mutation")
    return {transfer["client"]: (w.ROOT / transfer["client"]).read_bytes(),
            recover["client"]: (w.ROOT / recover["client"]).read_bytes(), OWNER: b"".join(after),
            "lean-toolchain": (w.ROOT / "lean-toolchain").read_bytes(),
            "lakefile.toml": b'name = "badOwnerInput"\n',
            "lake-manifest.json": (b'{"version": "1.3.0",\n "packagesDir": ".lake/packages",\n "packages": [],\n'
                                   b' "name": "badOwnerInput",\n "lakeDir": ".lake",\n "fixedToolchain": false}\n')}


def prepare(data, row):
    data.mkdir()
    if row == COM:
        (data / "tool").mkdir()
    for tag, _, groups in extensions(row):
        out = data / ("extra-" + tag.lower())
        (out / "objects").mkdir(parents=True)
        if list(units(tag)):
            (out / "native").mkdir()
        if any(role == "witness" for _, role, _ in modules(groups)):
            (out / "witness").mkdir()
        if tag == "mutant":
            for name, content in overlay().items():
                p = out / "overlay" / name
                p.parent.mkdir(parents=True, exist_ok=True)
                with p.open("xb") as stream:
                    stream.write(content)


def stream(folder, name):
    return folder / (name + ".stdout"), folder / (name + ".stderr")


def artifact(folder, step):
    data = folder / "data"
    args = step["argv"]
    if args[0] == "lean":
        return digest(Path(args[args.index("-o") + 1]))
    if len(args) > 1 and args[1] == "import":
        return digest(Path(args[3]))
    stage, _, target = step["name"].partition("-")
    if stage == "verify":
        return w.snapshot(build(data, target))
    if stage == "create":
        return w.snapshot(data / target)
    return None


def record(folder, step, lo, hi, status):
    out, err = stream(folder, step["name"])
    return dict(step, startNs=lo, endNs=hi, exit=status, stdout=digest(out), stderr=digest(err),
                artifact=artifact(folder, step) if type(status) is int and status == 0 else None)


def seal(folder, row, job, pin, lo, hi, rows):
    need(re.fullmatch("[a-f0-9]{64}", pin) and type(lo) is type(hi) is int and 0 < lo < hi, "review or clock")
    expected = list(steps(folder, row))
    same(len(rows), len(expected), "step count")
    names = [s["name"] for s in expected]
    need(len(names) == len(set(names)), "duplicate stage ID")
    previous = lo
    for spec, got in zip(expected, rows, strict=True):
        left, right = got["startNs"], got["endNs"]
        need(type(left) is type(right) is int and previous <= left < right <= hi, "serial step clock")
        out, err = stream(folder, spec["name"])
        need(out.stat().st_nlink == err.stat().st_nlink == 1 and not err.stat().st_size, "aliased or noisy streams")
        same(got, record(folder, spec, left, right, 0), "observed child " + spec["name"])
        previous = right
    return dict(schema=SCHEMA, row=row, command=key(job), review=pin, startNs=lo, endNs=hi,
                exit=0, steps=rows, artifacts=w.snapshot(folder / "data"))


def before_use(data, step):
    """Check producer data before installing it, and installed files before verification."""
    name = step["name"]
    action, _, target = name.partition("-")
    if action in ("install", "pair") and target in c.GROUPS:
        consumers.bundle(data / target, c.expectations(target)[target])
    if action == "verify":
        project = data / ("pair" if target == "Both" else "only-" + target)
        c.installed(project, target, c.expectations(target))
    if action == "mutant" and step["argv"][1:2] == ["import"]:
        origin = data / "extra-mutant" / "overlay"
        same(step["cwd"], str(origin), "mutant checkout")
        expected = overlay()
        c.exact(origin, list(expected))
        for path, raw in expected.items():
            need((origin / path).read_bytes() == raw, "changed mutant input " + path)


def produce(root, src, slots, job, review_pin, invoke, clock=time.monotonic_ns):
    """Trusted supervisor supplies invoke(step, stdout, stderr). Never retry an old directory."""
    same(job, bind(root, src, slots, True), "approved comparison")
    need(re.fullmatch("[a-f0-9]{64}", review_pin), "review pin")
    folder = root / job["output"]
    row = slots[0]["row"]
    folder.mkdir(mode=0o700)
    rows, lo, step = [], clock(), None
    try:
        prepare(folder / "data", row)
        for step in steps(folder, row):
            before_use(folder / "data", step)
            out, err = stream(folder, step["name"])
            with out.open("xb") as stdout, err.open("xb") as stderr:
                left = clock()
                code = invoke(step.copy(), stdout, stderr)
                right = clock()
            rows.append(record(folder, step, left, right, code))
            need(type(code) is int and code == 0 and not err.stat().st_size, "failed " + step["name"])
        hi = clock()
        receipt = seal(folder, row, job, review_pin, lo, hi, rows)
        path = folder / "receipt.json"
        w.write(path, receipt)
        return dict(command=key(job), startNs=lo, endNs=hi, exit=0, sha256=digest(path))
    except Exception as exc:
        w.write(folder / "failed.json", dict(command=key(job), steps=rows, pending=step, error=type(exc).__name__))
        raise


def output(folder, name):
    return c.regular(stream(folder, name)[0]).read_bytes().decode("utf8")


def packages(folder, row, records):
    data, packages = folder / "data", {}
    for target in TARGETS[row]:
        combined = target == "Both"
        project = data / ("pair" if combined else "only-" + target)
        dest = build(data, target)
        bundles = c.expectations(target)
        same([p.name for p in project.iterdir()], ["packages"], "installed project")
        for n, bundle in bundles.items():
            same(w.snapshot(data / n), w.snapshot(project / "packages" / n), "installed package " + n)
            module, pin = pkg.RESULTS[n]
            same(dict(bundle["files"])[str(CLIENT / (module + ".lean"))], pin, "reviewed judgments")
            for action in ("create", "pair" if combined else "install"):
                verb = "created" if action == "create" else "installed"
                same(output(folder, action + "-" + n), f"{verb} {n} v1 ({len(bundle['files'])} sources)\n",
                     "package action " + n)
        plans, files, deps = c.installed(project, target, bundles)
        report = c.check_output(dest, c.default_prefix(), plans, files, deps, bundles, False)
        profile = pkg.shape(plans)
        same(report["replay"], profile["replay"], "named package replay")
        count, replay, _ = w.SIZES[target]
        same(report["coverage"], dict(compiled=replay, replayAcknowledgements=replay, individuallyFresh=False,
                                      newBodyCredits=0, measuredClaims=count), "package scope")
        step = records["verify-" + target]
        child = w.nested(dest / "logs", step["name"], profile["jobs"], step["startNs"], step["endNs"])
        log = "".join(f"{name} 0 ({entry['endMs'] - entry['startMs']} ms)\n"
                      for name, entry in report["invocations"].items())
        same(output(folder, step["name"]), log + f"verified {target}, {count} claims\n", "verifier log")
        signatures = {u["mod"]: c.native(dest / "native" / (u["mod"] + ".lean"), u, dest)
                      for p in plans for u in p["translations"]}
        packages[target] = dict(declarations=signatures, ownersMs=pkg.prices(profile, report, child), roleMs=report["totalChildMs"],
                                orders=pkg.include_orders(plans), claims=profile["claims"], modules=report["modules"],
                                replay=report["replay"], roots={m: [n for n, _ in a["axioms"]]
                                                               for m, a in report["audit"].items()})
    if row == COM:
        same(output(folder, "tool"), "", "package tool")
        c.exact(data / "tool", ["SourcePackage.olean"])
        w.install_output(output(folder, "install-tests").splitlines())
        w.snapshot(data / "controls")
    return packages


def reports(name, source, text, universe):
    if name == "EqualAudit":
        same(text, "checked the two unchanged client proofs, fresh bindings, provider, links and witnesses\n",
             "candidate audit")
        text = ""
    result = c.audit_text(name, source, text, universe)
    got = result["duplicateOccurrences"]
    if name == "ShiftAudit":
        same(got, [["Theseus.Framework.Transport." + suffix, "Stable", "Theseus.Framework.TransportBody"]
                   for suffix in ("Shift.action.eq_1", "Action.mk.congr_simp")], "shift occurrences")
    elif name == "CompareCountdownAudit":
        same(len(got), 1, "candidate occurrence count")
        decl, left, right = got[0]
        same([decl, sorted([left, right])], ["Accumulator.Equal.remaining.eq_1",
             ["CompareCountdownDirect", "CompareCountdownManual"]], "candidate helper")
    else:
        same(got, NOTICES.get(name, []), "proof occurrences " + name)
    return [n for n, _ in result["axioms"]]


def extension(folder, family, base, groups):
    here = folder / "data" / ("extra-" + family.lower())
    public, names, files = dict(base["modules"]), [], []
    roots = {}
    origin = w.ROOT
    if family == "mutant":
        origin = here / "overlay"
        for name, content in overlay().items():
            files.append("overlay/" + name)
            same(digest(origin / name), coverage.digest(content), "provider control source " + name)

    def text(name):
        return output(folder, family + "-" + name)

    def compiled(name, where):
        need(name not in public, "overlapping module " + name)
        obj = where + "/" + name + ".olean"
        with c.regular(here / obj).open("rb") as f:
            header = f.read(16)
        need(header.startswith(b"olean") and header[7:].startswith(b"4.37.1\0"), "object " + name)
        public[name] = where
        names.append(name)
        files.append(obj)

    signatures, native = {}, {}
    for unit in units(family):
        m = unit["mod"]
        dest = "native/" + m + ".lean"
        files.append(dest)
        c.quoted({x: origin / x for x in c.inputs(unit)}, unit)
        for action in ("write", "check"):
            same(text(action + "-" + m), f"Checked {c.inputs(unit)[0]} as {unit['decl']} in {here / dest}\n",
                 "native " + m)
        sig = c.native(here / dest, unit, origin)
        native[m] = sig
        if family == "mutant":
            original = {"BadOwnerB": "B", "BadTransferB": "ClientTransferB", "BadRecoverB": "ClientRecoverB"}[m]
            same(sig, base["declarations"][original], "changed B declarations " + original)
        group = (unit["headers"][0], *unit["includes"])
        same(signatures.setdefault(group, sig), sig, "inconsistent client declarations")
        same(text(m), "", "native compile " + m)
        compiled(m, "native")
    universe = set(public) | {m for m, _, _ in modules(groups)}
    for m, role, f in modules(groups):
        source = c.regular(w.ROOT / f).read_text()
        for imp in re.findall(r"^import ([A-Za-z0-9_.]+)$", source, re.M):
            if imp.split(".")[0] in c.EXTERNAL:
                continue
            need(imp in public, "unavailable dependency " + imp)
            if role == "witness":
                need(public[imp] == "native" and imp in names, "witness depends on producer")
            elif role != "observation":
                need(public[imp] != "witness", "early observation " + imp)
        compiled(m, "witness" if role == "witness" else "objects")
        roots[m] = reports(m, source, text(m), universe)
    c.exact(here, files)
    same(sorted(text("replay").splitlines()), sorted("replaying " + n for n in names), "proof replay " + family)
    return dict(roots=roots, replay=names, declarations=native)


def claims(slots, base, extra):
    """Owner module AND fully qualified name. Cross-audits consume the results,
    never serve as a method or as the independent execution witness.
    """
    row, ledger = slots[0]["row"], {}

    def require(label, table, family, module, ns, words):
        expected = [ns + "." + n for n in words.split()]
        seen = table[family]["roots"][module]
        need(all(seen.count(n) == 1 for n in expected), "missing or duplicate " + module + " " + words)
        ledger.setdefault(label, []).extend([[family, module, n] for n in expected])

    first = "Accumulator.Client.Single"
    baseline = "Accumulator.Baseline"
    compare = "Accumulator.Comparison"
    require("A", base, "A", "AccumulatorMethods", first, "spec")
    require("A", base, "A", "AccumulatorLink", first, "stepComplete refuseComplete")
    require("A", base, "A", "AccumulatorClient", "Accumulator.Client", "step refuse Complete.verified")
    require("A", base, "A", "AccumulatorWitness", "Accumulator.Client.Reachable", "stepA refuseA")
    require("A", base, "A", "AccumulatorResults", "Accumulator.Client", "stepA_exact refuseA_exact")
    require("A", extra, "A", "CompareAPrivate", baseline, "selected")
    require("A", extra, "A", "CompareAManual", baseline, "record manual stepManual refuseManual")
    require("A", extra, "A", "CompareAMatch", baseline, "matched choice stepMatched refuseMatched")
    require("A", extra, "A", "CompareObservable", "Pair", "observe")
    require("A", extra, "A", "CompareAResults", baseline, "finish stepD stepM stepG refuseD refuseM refuseG")
    if row == SUB:
        cap = "Accumulator.Client.Capacity"
        require("C", extra, "C", "EqualBindings", cap, "oneChecked twoChecked same stepOpen refuseOpen")
        require("C", extra, "C", "EqualProvider", "Accumulator.Equal", "accepts reflects changed")
        require("C", extra, "C", "EqualWitness", cap, "stepWitness refuseWitness")
        require("C", extra, "C", "EqualResults", cap, "stepExact refuseExact outcomes charges costDrift stale")
        for part, names in {"Private": "selected", "Direct": "direct", "Manual": "record manual",
                            "Match": "matched choice", "Results": "stepD stepM stepG refuseD refuseM refuseG",
                            "Link": "stepDirect refuseDirect stepManual refuseManual stepMatched refuseMatched",
                            "Controls": "narrower weaker strongerPre weakerPost drift footprint stale"}.items():
            require("C", extra, "C", "CompareCountdown" + part, compare, names)
        controls = dict(zip(CONTROLS[row], [compare + "." + n for n in
                                            ("strongerPre", "weakerPost", "drift", "stale")], strict=True))
    else:
        require("B", base, "B", "OwnerInstall", "Owner.Install", "transferOps recoverOps transferred")
        require("B", base, "B", "OwnerComplete", "Owner.Install", "recovered rejectSwap")
        require("B", base, "B", "OwnerWitness", "Owner.Reachable", "transfer recover")
        require("B", base, "B", "OwnerResults", "Owner",
                "transfer_exact recover_exact transfer_walk recover_walk rejectForgottenRelease rejectUnreplaced")
        require("B", extra, "B", "CompareOwnerManual", "Owner.Baseline",
                "realize transferOps recoverOps transferred recovered")
        require("B", extra, "B", "CompareObservable", "Pair", "observe")
        require("B", extra, "B", "CompareOwnerResults", "Owner.Baseline", "finish transferD transferM recoverD recoverM")
        require("Both", base, "Both", "CombinedResults", "Combined",
                "exactAB exactBA walkAB_iff walkBA_iff sameWalk rejectReversed rejectOld rejectExtraSlot")
        require("Both", base, "Both", "CombinedWitness", "Combined.Reachable", "walkAB walkBA storageAB storageBA")
        require("Both", extra, "shift", "ShiftRoutes", "ShiftRoutes",
                "prefixA prefixB prefixAB prefixBA manualA manualB manualAB manualBA")
        require("Both", extra, "shift", "ShiftResults", "ShiftResults",
                "prefixAB prefixBA manualAB manualBA sameTrace rejectReversed")
        require("Both", extra, "shift", "StableControls", "Pair.Stable", "changedLookup changedCleanup")
        for module, names in MUTANT_ROOTS.items():
            need(names, "no registered broken-provider control in " + module)
            for n in names:
                ns, last = n.rsplit(".", 1)
                require("broken", extra, "mutant", module, ns, last)
        need(ledger.get("broken") and extra["scope"]["replay"] == ["PackageRogue", "PackageRejected"],
             "missing provider or scope rejection")
        controls = dict(zip(CONTROLS[row], ["install-tests/conflicting declaration Accumulator",
                            "install-tests/missing source dependency " + OWNER,
                            ledger["broken"], "PackageRejected"], strict=True))

    def route(s):
        case, arm = s["case"], ARMS[row].index(s["arm"])
        tag = {"api-a": "A", "api-b": "B", "combined": "Both", "candidate": "C"}[case]
        if case == "combined":
            method = ("prefix", "manual")[arm]
            methods = ["ShiftRoutes." + method + suffix for suffix in ("A", "B")]
            links = ["ShiftRoutes." + method + suffix for suffix in ("AB", "BA")]
            observations = ["ShiftResults." + method + suffix for suffix in ("AB", "BA")]
        elif case == "api-b":
            ns = ("Owner.Install", "Owner.Baseline")[arm]
            methods = [ns + "." + call + "Ops" for call in ("transfer", "recover")]
            links = [ns + "." + link for link in ("transferred", "recovered")]
            observations = ["Owner.Baseline." + call + "DM"[arm] for call in ("transfer", "recover")]
        else:
            calls = ("step", "refuse")
            ns = compare if case == "candidate" else baseline
            direct = case == "api-a" and arm == 0
            methods = [first + ".spec" if direct else ns + "." + ("direct", "manual", "matched")[arm]]
            links = [(first if direct else ns) + "." + call +
                     ("Complete" if direct else ("Direct", "Manual", "Matched")[arm]) for call in calls]
            observations = [ns + "." + call + "DMG"[arm] for call in calls]
        need(set(methods + links + observations) <= {n for _, _, n in ledger[tag]}, "unobserved slot root")
        return dict(slot=s["slot"], case=case, arm=s["arm"], methods=methods, links=links, observations=observations,
                    controls={n: controls[next(k for k in controls if k.split("@")[0] == n)] for n in s["controls"]})
    return dict(ordered=[route(s) for s in slots], owners=ledger)


def lenses(row, counts):
    # Explicit overlapping views. A combined file can serve several obligations.
    chosen = {
        SUB: {"contract-implications": "CompareCountdownRule CompareAPrivate CompareCountdownPrivate EqualProvider",
              "realization-laws": "CompareCountdownRule CompareAManual CompareCountdownManual CompareCountdownSearch",
              "reselection": "EqualBindings EqualProvider CompareAMatch CompareCountdownMatch CompareCountdownSearch"},
        COM: {"public-records": "AccumulatorPublic OwnerPublic OwnerSingle CompareCountdownRule",
              "provider-links": "AccumulatorLink CompareAManual OwnerInstall OwnerComplete CompareOwnerManual "
                                "CombinedLinks ShiftClients ShiftRoutes",
              "include-order-map": "PairBindings Shift PrefixBinding TransportSource GeneralA GeneralB"},
    }[row]
    same(list(chosen), CHARGE[row], "charge views")
    result = {}
    for label, stems in chosen.items():
        names = stems.split()
        files = [p for p in counts if Path(p).stem in names and Path(p).suffix == ".lean"]
        same(sorted(Path(f).stem for f in files), sorted(names), "scope for " + label)
        result[label] = dict(files=files, inclusiveTokens=sum(counts[f] for f in files))
    return result


def price(folder, row):
    """Whole application union and a non-additive pinned supplemental view.
    Load only the trusted readers from the reviewed tree. No child process.
    """
    script = w.ROOT / BASE / "pair" / METER[row][0]
    reader = runpy.run_path(str(script))
    expected = reader["report"](reader["load"]()) if row == SUB else reader["count"]()
    same(c.parse(output(folder, "meter"), "meter"), expected, "supplemental prices")
    if row == SUB:
        same([expected["schema"], expected["independentRouteCosts"],
              *[expected["scopes"][name]["constructor"] for name in "ACD"]],
             ["substitution-cost/1", None, 4, 4, 5], "matched cost and drift")
    else:
        same(expected["id"], "transport", "supplement scope")
    meter = runpy.run_path(str(w.ROOT / "scripts/framework_measure.py"))
    counts = {}
    for f in sorted(source_files(row)):
        if f.suffix in (".lean", ".hpp", ".cpp"):
            counts[str(f)] = len(meter["WORD"].findall(meter["strip_comments"]((w.ROOT / f).read_text(), f.suffix)))
    return dict(wholeByFile=counts, wholeSum=sum(counts.values()), overlappingViews=lenses(row, counts),
                supplement=expected, completeArmAttribution=False)


def check(root, src, slots, job, review_pin, before):
    """The approved before record must be independently authenticated by the supervisor."""
    same(job, bind(root, src, slots), "approved comparison")
    row, folder = slots[0]["row"], root / job["output"]
    path = folder / "receipt.json"
    need(c.regular(path).stat().st_nlink == 1, "aliased receipt")
    receipt = coverage.read(path, before["sha256"])
    lo, hi, rows = receipt["startNs"], receipt["endNs"], receipt["steps"]
    same(before, dict(command=key(job), startNs=lo, endNs=hi, exit=0, sha256=digest(path)), "approval")
    same(receipt, seal(folder, row, job, review_pin, lo, hi, rows), "comparison receipt")
    files = ["receipt.json", "data", *(p.name for s in rows for p in stream(folder, s["name"]))]
    same(sorted(p.name for p in folder.iterdir()), sorted(files), "comparison files")
    data = ["A", "only-A", "check-A", *("extra-" + t.lower() for t, _, _ in extensions(row))]
    if row == COM:
        data.extend("B Both only-B check-B pair check-pair tool controls".split())
    same(sorted(p.name for p in (folder / "data").iterdir()), sorted(data), "comparison outputs")
    records = {s["name"]: s for s in rows}
    base = packages(folder, row, records)
    extra = {tag: extension(folder, tag, base[target], groups) for tag, target, groups in extensions(row)}
    conclusions = claims(slots, base, extra)
    costs = price(folder, row)
    same(w.snapshot(folder / "data"), receipt["artifacts"], "modified comparison objects")
    same(digest(path), before["sha256"], "modified receipt")
    return dict(schema=SCHEMA, revision=src["commit"], observation=before["sha256"],
                row=row, packages=base, extensions=extra, conclusions=conclusions, cost=costs,
                stageNs={k: r["endNs"] - r["startNs"] for k, r in records.items()},
                elapsedNs=hi-lo, ordinaryCredits=0, decision=None, acceptance=False, newBodyCredits=0)

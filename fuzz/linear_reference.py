"""Opt-in Ephyra reference proofs with two checked linear range certificates."""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import asdict
from hashlib import sha256
import os
from pathlib import Path
import shutil

import proof_campaign as campaign
import proof_scalar
import scalar_comparison as scalar
from source_views import ROOT, check_axioms, digest, run, setup, write

BOUNDS = "tests.framework.pure.ScalarBounds"
LEMMA = "Theseus.Tests.ScalarBounds"
ORDER = {
    "Program": (),
    "Caller": ("Program",),
    "Body": ("Program",),
    "Facts": ("Program",),
    "Link": ("Program", "Body", "Caller", "Facts"),
    "Witness": ("Program",),
    "Audit": ("Program", "Body", "Caller", "Facts", "Link", "Witness"),
}


def body(c):
    if c.family != "reference":
        raise ValueError("only the reference property is supported")
    proof_scalar.check(c.family, c.shape, c.n, c.k)
    domain, update, suffix, _, _ = scalar.intent(c)
    d = proof_scalar.first_addend(c.shape, c.k)
    return scalar.module(["Program", "Theseus.Framework.Reference", BOUNDS], f"""
theorem implementation (x : Int) (domain : {domain}) :
    RefSpec program "f" x {update} ({update} {suffix}) := by
  obtain ⟨hx, room⟩ := domain
  cpp_enter
  cpp_step
  · guard_target = Fits (x + {d})
    exact {LEMMA}.fits hx room (by decide) (by decide)
  cpp_resume""")


def audit(c):
    controls = c.render("controls")
    if set(controls) != {"return", "cell", "range"}:
        raise ValueError("missing scalar controls")
    source = scalar.audit(c, controls)
    marker = "\nnamespace Campaign\n"
    if source.count(marker) != 1:
        raise ValueError("changed scalar audit scope")
    extra = f"""
  importBarrier [`Caller,`Facts,`Witness] [`{BOUNDS}]
  let linear := [``{LEMMA}.fits,``{LEMMA}.lowerProof,``{LEMMA}.upperProof,
    ``Theseus.Framework.Pure.Linear.replay]
  audit "first expression" [body] excluded linear
  audit "linked certificates" [``Campaign.verified] excluded linear
  audit "independent client" [caller] linear []
  audit "absent hypotheses"
    [``{LEMMA}.missingUpper, ``{LEMMA}.missingLower,
     ``{LEMMA}.missingWithin, ``{LEMMA}.missingNonneg]
    (body :: caller :: excluded) [``Theseus.Framework.Pure.Linear.replay]
"""
    campaign.screen(extra)
    return source.replace(marker, extra + marker)


def plan(c):
    # The first four modules have no oracle or execution witness in scope.
    return dict(Caller=scalar.scalar(c)["Caller"], Body=body(c), Facts=scalar.facts(c),
                Link=scalar.link(c), Witness=scalar.witness(c), Audit=audit(c))


def search(folder, paths, support, installed, *, body_proof=False):
    roots = [str(folder / m) for m in paths]
    if body_proof or "Body" in paths:
        roots.append(str(support))
    return os.pathsep.join([*roots, installed])


def verify(folder, point, c, support, installed):
    folder.mkdir()
    source, spec = c.render("source"), c.spec()
    modules = plan(c)
    record = dict(point=point, case=asdict(c), spec=spec, source=digest(source),
                  body_class="assisted", claim="first range obligation", status="failed",
                  proposed={name: digest(src) for name, src in modules.items()})
    write(folder / "input.json", record)
    (folder / "case.cpp").write_text(source)
    try:
        record["stage"] = "translation"
        program = campaign.translate(folder, True)
        record["translation"] = digest(program)
        record["stage"] = "execution"
        campaign.execute(folder, spec["allowed"], record)
        modules = {"Program": program, **modules}
        if list(modules) != list(ORDER):
            raise ValueError("unexpected proof order")
        for name, src in modules.items():
            path = folder / name
            path.mkdir()
            roots = search(folder, ORDER[name], support, installed, body_proof=name == "Body")
            record.setdefault("paths", {})[name] = roots
            output = scalar.compile_module(path, record, name, src, roots)
            if name == "Audit":
                record["audited"] = check_axioms(src, output, scalar.NAMESPACE)
        names = [BOUNDS, *ORDER]
        env = dict(os.environ, LEAN_PATH=search(folder, ORDER, support, installed))
        lines = run(folder, record, "replay", "leanchecker", "-v", *names, env=env).splitlines()
        if Counter(lines) != Counter("replaying " + n for n in names):
            raise ValueError("incomplete named replay")
        record.update(status="pass", controls=["stale_source", "edited_id", "return", "cell",
                                              "range", "missingUpper", "missingLower",
                                              "missingWithin", "missingNonneg"])
    except Exception as exc:
        record["error"] = str(exc)
        raise
    finally:
        write(folder / "result.json", record)
    print(point, record["case"], record["audited"], record["status"], flush=True)


def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("support", type=Path, help="module root for " + BOUNDS)
    parser.add_argument("out", type=Path)
    parser.add_argument("--boundaries", action="store_true", help="include the two existing reference edges")
    args = parser.parse_args()
    work = args.out.resolve()
    bounds = args.support.resolve() / BOUNDS.replace(".", "/")
    if ROOT in work.parents or os.pathsep in str(work):
        parser.error("use an external directory without path separators in its name")
    work.mkdir()
    setup(work)
    support = work / "support"
    local = support / bounds.with_suffix(".olean").relative_to(args.support.resolve())
    local.parent.mkdir(parents=True)
    shutil.copyfile(bounds.with_suffix(".olean"), local)
    # Keep the pinned generator and importer private even during a concurrent build.
    gen = work / "proofs"
    shutil.copy2(campaign.BINARY, gen)
    campaign.BINARY = gen
    installed = campaign.checked("lake", "env", "printenv", "LEAN_PATH").strip()
    os.environ.setdefault("EPHYRA_TESTS", "1")
    os.environ.setdefault("EPHYRA_SEED", "122107")
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
    tasks = [(point, c) for _, point, c in campaign.draws("reference")]
    if args.boundaries:
        tasks += [(f"edge-{i}", campaign.Case("reference", *v))
                  for i, v in enumerate(campaign.BOUNDARIES["reference"])]
    if not tasks or len({key for key, _ in tasks}) != len(tasks):
        parser.error("empty or duplicated selection")
    files = [Path(__file__), ROOT / "fuzz/Cargo.lock", ROOT / "fuzz/proof_scalar.py",
             ROOT / "fuzz/proof_campaign.py", ROOT / "fuzz/scalar_comparison.py",
             ROOT / (BOUNDS.replace(".", "/") + ".lean"), gen, local, work / "theseus"]
    hashes = {str(p): file_hash(p) for p in files}
    write(work / "plan.json", dict(credit=False, files=hashes, installed=installed,
                                   cases=[(key, asdict(c)) for key, c in tasks]))
    for i, (point, c) in enumerate(tasks):
        verify(work / str(i), point, c, support, installed)
    if hashes != {str(p): file_hash(p) for p in files}:
        raise ValueError("changed input during check")
    write(work / "completed.json", dict(cases=len(tasks), credit=False))


if __name__ == "__main__":
    main()

"""Two native callers, both terminal forms of cpp_series and budget controls."""
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path.cwd()
FIX = Path(__file__).resolve().with_name("framework")
sys.path.insert(0, str(ROOT / "fuzz"))
from proof_campaign import screen
from source_views import check_axioms, digest, run


def verify(folder):
    cli = Path(os.environ.get("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve()
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="1")
    record, modules = {}, []
    for pin in (".lake", "lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        (folder / pin).symlink_to(ROOT / pin)

    def build(mod):
        modules.append(mod)
        src = folder / f"{mod}.lean"
        if mod != "SeriesAudit":
            screen(src.read_text())
        return run(ROOT, record, mod, "lake", "env", "lean", "-j1", "-DwarningAsError=true",
                   "-R", folder, "-o", src.with_suffix(".olean"), src, env=env)

    header = Path("examples/library/int_list.hpp")
    (folder / header).parent.mkdir(parents=True)
    shutil.copyfile(ROOT / header, folder / header)
    for name in ("list", "stamp"):
        src = f"series_{name}.cpp"
        shutil.copyfile(FIX / src, folder / src)
        mod = "Series" + name.title()
        target = folder / f"{mod}.lean"
        args = [cli, "import", src, target.name, "--name", f"Series.{name}"]
        inputs = [folder / src]
        if name == "list":
            args.extend(["--link", header])
            inputs.append(folder / header)
        run(folder, record, f"write-{mod}", *args, "--write")
        saved = target.read_text()
        run(folder, record, f"read-{mod}", *args)
        if target.read_text() != saved or any(digest(s.read_text()) not in saved for s in inputs):
            raise ValueError(f"translation or digest mismatch for {src}")
        build(mod)
    for mod in ("SeriesOpen", "SeriesControls", "SeriesLink", "SeriesWitness"):
        shutil.copyfile(FIX / f"{mod}.lean", folder / f"{mod}.lean")
        build(mod)
    common = (ROOT / "tests/LogicDependencies.lean").read_text()
    walk = common[common.index("private def dependencies"):common.index("/-- A public tactic")]
    template = (FIX / "SeriesAudit.lean.in").read_text()
    screen(template)
    code = template.replace("-- DEPENDENCY CHECKS", walk)
    (folder / "SeriesAudit.lean").write_text(code)
    if check_axioms(code, build("SeriesAudit"), "Series") != 11:
        raise ValueError("incomplete series axiom inventory")
    log = run(ROOT, record, "replay", "lake", "env", "leanchecker", "-v", *modules, env=env)
    if sorted(log.splitlines()) != sorted(f"replaying {m}" for m in modules):
        raise ValueError(f"incomplete replay: {log}")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        verify(Path(tmp))
    print("Checked both cpp_series exits, five rejections, counts, list link, witnesses and replay")

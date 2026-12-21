"""Optional readback of the original development receipts. Never invokes Lean."""
from hashlib import sha256
import re

# File stems for the timing and diagnostic records. The final three
# checker calls are indivisible scopes. Keep earlier attempts separate.
RUNS = {
    "Direct-01": "Direct",
    "SharedLoops-02": "SharedLoops",
    "Shared-01": "Shared",
    "SharedAudit-02": "SharedAudit",
    "direct.kernel": ["Direct"],
    "shared.kernel": ["Theseus.Framework.Dependencies", "Shared", "SharedLoops", "SharedAudit"],
    "direct-01/": "SharedIdentityDirect",
    "shared-01/": "SharedIdentity",
    "audit-01/": "SharedIdentityAudit",
    "kernel-01/": ["SharedIdentityDirect", "SharedIdentity", "SharedIdentityAudit"],
}


def timing(text, target):
    def unique(regex):
        x, = re.findall(regex, text, re.M)
        return x
    minutes, seconds = unique(r"Elapsed .*?: (\d+):(\d+\.\d{2})$")
    cmd = unique(r'Command being timed: "(.*)"$')
    if not cmd.endswith(target) or unique("Exit status: (.+)$") != "0":
        raise ValueError("wrong timing scope")
    return dict(elapsedCs=int(minutes)*6000 + int(seconds.replace(".", "")),
                cpuCs=sum(int(unique(k + r" time \(seconds\): (\d+\.\d{2})$").replace(".", ""))
                          for k in ("User", "System")),
                rssKiB=int(unique(r"Maximum resident set size \(kbytes\): (\d+)$")))


def observe(root, modules):
    engine = root / "shared-01/engine-02"
    source = sha256(modules["Dependencies"].encode()).hexdigest() + "  Theseus/Framework/Dependencies.lean"
    if ((engine / "status.txt").read_text() != "exit=0\n" or
            (engine / "input.txt").read_text().splitlines().count(source) != 1):
        raise ValueError("missing untimed record construction")
    out = {}
    for key, unit in RUNS.items():
        identity = key.endswith("/")
        base = root / ("shared-identity-01" if identity else "shared-loop-01")
        stem = key if identity else key + "."
        time, log = (base / (stem + suffix) for suffix in ("time", "log"))
        if identity and (base / key / "status").read_text() != "0\n":
            raise ValueError("missing success")
        lines = log.read_text().splitlines()
        if isinstance(unit, list):
            suffix = "leanchecker -v " + " ".join(unit)
            if lines != ["replaying " + mod for mod in reversed(unit)]:
                raise ValueError("replay coverage")
        else:
            snapshot = base / key / (unit + ".lean") if identity else base / (key + ".lean")
            suffix = f"/{unit}.olean tests/framework/edits/{unit}.lean"
            if snapshot.read_text() != modules[unit] or "lean -j1 -R tests/framework/edits -o " not in time.read_text():
                raise ValueError("changed proof input")
            if unit.endswith("Audit"):
                word = "equal statements" if identity else "compared"
                if len([x for x in lines if x.startswith(word)]) != 10 or len(set(lines)) != len(lines):
                    raise ValueError("audit coverage")
            elif not lines or any(not x.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]")
                                  for x in lines):
                raise ValueError("axioms")
        out[key] = dict(scope=unit, **timing(time.read_text(), suffix),
                        time=sha256(time.read_bytes()).hexdigest(), log=sha256(log.read_bytes()).hexdigest())
    return out

"""Tutorial invariant control. Use private source-SDK search roots and a fresh local project."""
from collections import Counter
from pathlib import Path
import os
import re

import b1_sdk as sdk
from b1_packages import c, w, need, same, digest

SELF = w.BASE / "b1_stamp.py"
TUTORIAL = w.BASE / "tutorial"
PINS = {
    "StampAudit.lean": "b2b03fbff6589682455c04cb1e7be9787afce76dfd9abc53620f95b8ad3374fa",
    "StampClient.lean": "34e236e7b748306e09c3146e9d05745315107b855da02dc927ecd6f57013dbe3",
    "StampEdit.lean": "b3aedfe163b7d873e62dcf99e3845c408b94a688ee0afba0a8559a4168d5afcb",
    "StampLink.lean": "d20c1a6e5f03e951a66d0a98026b7b3bde26965e2fa48c25cd8b13438648b954",
    "StampModel.lean": "5cc8665c132423c3194fcd048557f9f70def2f8fa161b1cd2e2a18dc44e5e27d",
    "StampProvider.lean": "20f1aabb079ea0dc1a3050decaf000159b514b60ffc7fa4c90956da6a5d2d881",
    "StampSpec.lean": "9629ee125386484c51adc0e96ac361696fde0994b57ccf54ece6ca737580c109",
    "StampWitness.lean": "2b4d8a5e21b8c7b45f1a60b19daa6a9e13a1d18bb66c40b0a73d4072c3389285",
    "stamp.hpp": "c4f7a4ee14ee7869abcaeeb43ac89419934c815cde8c3f12ca7cdaaeda846842",
    "main.cpp": "5e36095bd780753aee88534ee5709b3e57d4b91aee6d30544367b3fbb69db126",
    "revised/stamp.hpp": "59c25a42342963f05c6a18150aca18e8770c9ad655539063055d9291521a4bf1",
}
PROOF = """import StampModel

namespace Stamp
theorem repaired : ∀ (xs : List Int) (j : Nat), j+1 ≤ xs.length →
    (window 6 xs (j+1)).set j 6 = window 6 xs j :=
  (model 6).step
#print axioms Stamp.broken
#print axioms Stamp.repaired
end Stamp
"""
UNITS = {
    "StampHeader": ("old", "Stamp.library", ""),
    "StampMain": ("old", "Stamp.original", "main.cpp"),
    "RevisedHeader": ("new", "Stamp.revision", ""),
    "RevisedMain": ("new", "Stamp.changed", "main.cpp"),
}
BASIC = ["StampModel", "StampProbe"]
ALL = ["StampSpec","StampMain","StampClient","StampHeader",*BASIC,"StampProvider",
       "RevisedHeader","RevisedMain","StampEdit","StampWitness","StampLink","StampAudit"]
SITE = ["footprint stamp.hpp:6:9 – stamp.hpp:6:23, Theseus.Framework.VC.advance",
        "slice input ((model 6).image xs (j + 1)).set (j + 1 - 1) 6, slots 2"]


def originals(full):
    return [str(TUTORIAL/f) for f in (PINS if full else ["StampModel.lean"])]


def material(full):
    data = {"StampProbe.lean":PROOF.encode()}
    for f in originals(full):
        p = w.ROOT / f
        rel = str(Path(f).relative_to(TUTORIAL))
        same(digest(p),PINS[rel],"tutorial source "+f)
        dest = {"stamp.hpp":"old/stamp.hpp","revised/stamp.hpp":"new/stamp.hpp",
                "main.cpp":"old/main.cpp"}.get(rel,rel)
        data[dest] = p.read_bytes()
    if full:
        data["new/main.cpp"] = data["old/main.cpp"]
        for d in ("old/","new/"):
            data[d+"lean-toolchain"] = (w.ROOT/"lean-toolchain").read_bytes()
            data[d+"lakefile.toml"] = b'name = "stamp"\n'
            data[d+"lake-manifest.json"] = (b'{"version":"1.2.0","name":"stamp","packagesDir":".lake/packages",'
                                             b'"packages":[],"lakeDir":".lake"}\n')
    return data


def steps(folder, full):
    consumer = folder.parent / sdk.SOURCE
    support = sdk.roots(consumer,c.canonical(c.default_prefix()))
    env = dict(w.environment(),LEAN_PATH=os.pathsep.join(map(str,support)))
    proof = dict(env,LEAN_PATH=os.pathsep.join(map(str,[folder,*support])))
    modules = ALL if full else BASIC
    for m in modules:
        if m in ("StampSpec","RevisedHeader"):
            version = "old" if m=="StampSpec" else "new"
            for name,(d,decl,client) in UNITS.items():
                if d != version:
                    continue
                path = str(folder/(name+".lean"))
                mode = ["--link","stamp.hpp"] if client else ["--library"]
                import_cmd = [str(consumer/sdk.CLI),"import",client or "stamp.hpp",path,
                              "--name",decl,*mode,"--declarations"]
                yield "write-"+name,folder/d,env,[*import_cmd,"--write"]
                yield "check-"+name,folder/d,env,import_cmd
        yield m,folder,proof,["lean","-j1","-DmaxHeartbeats=25000000","-R",str(folder),
                              "-o",m+".olean",m+".lean"]
    yield "replay",folder,proof,["leanchecker","-v",*modules]


def validate_text(name, text, modules, folder):
    lines = text.splitlines()
    if name.startswith(("write-","check-")):
        m = name.partition("-")[2]
        _,decl,client = UNITS[m]
        same(text,f"Checked {client or 'stamp.hpp'} as {decl} in {folder}/{m}.lean\n","tutorial translation")
    elif name == "replay":
        need(Counter(lines)==Counter("replaying "+m for m in modules),"tutorial replay")
    elif name == "StampProvider":
        same(lines[:2],SITE,"bad invariant diagnostic")
        need(len(lines)>2 and lines[2].startswith("⊢ ") and
             all(x.startswith(" ") for x in lines[3:]),"unexpected footprint output")
    elif name in ("StampProbe","StampAudit"):
        targets = ["broken","repaired"]
        if name=="StampAudit":
            targets = ["exactResult","exactEdit","wrong"]
            same(lines[:1],["Checked the caller, providers, links, adequacy and witnesses."],"stamp audit")
            lines=lines[1:]
        for theorem,line in zip(targets,lines,strict=True):
            hit = re.fullmatch(r"'Stamp\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
            need(hit and hit[1]==theorem,"theorem report "+theorem)
            deps=hit[2].split(", ") if hit[2] else []
            need(set(deps)<={"propext","Classical.choice","Quot.sound"} and len(deps)==len(set(deps)),
                 "tutorial assumptions")
    else:
        need(not text,"unexpected tutorial messages "+name)


def validate(folder, full, commands):
    inputs = material(full)
    for name,content in inputs.items():
        need(c.regular(folder/name).read_bytes()==content,"tutorial copy "+name)
    modules = ALL if full else BASIC
    expected = [*inputs,*(m+".olean" for m in modules)]
    for name,_,_,_ in steps(folder,full):
        out = folder/"log"/name/"stdout"
        validate_text(name,c.regular(out).read_text(),modules,folder)
        expected.extend("log/"+name+"/"+s for s in ("stdout","stderr"))
    for m in modules:
        path=folder/(m+".olean")
        with c.regular(path).open("rb") as f:
            hdr=f.read(16)
        need(hdr.startswith(b"olean") and hdr[7:].startswith(b"4.37.1\0"),"object version "+m)
        same(commands[m]["artifact"],digest(path),"compiled tutorial "+m)
    if full:
        signs={}
        for m,(version,decl,client) in UNITS.items():
            path=folder/(m+".lean")
            expected.append(m+".lean")
            pin=digest(path)
            same([commands[action+"-"+m]["artifact"] for action in ("write","check")],[pin,pin],
                 "native readback "+m)
            sig=c.native(path,dict(decl=decl,includes=[],client=client,headers=["stamp.hpp"]),folder/version)
            same(signs.setdefault(version,sig),sig,"declaration equality")
    c.exact(folder,expected)
    return dict(verifiedModel=["Stamp.broken","Stamp.repaired"], full=full,
                diagnostic=SITE if full else None, replay=modules, tree=w.snapshot(folder))

"""Apply the fixed shape and dependency audit to both accepted prior objects."""
from argparse import ArgumentParser
from pathlib import Path
import json
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prior import HERE, digest, require, run, write


def export(old, codec, out):
    data = json.loads((old / "priors.json").read_text())
    lean = data["compiler"]
    require(digest(Path(lean)) == data["compilerId"], "prior compiler changed")
    for mod, h in data["objects"].items():
        require(digest(Path(data["live"]) / "deps" / (mod+".olean")) == h, "different dependencies")
        require(not (codec / (mod+".olean")).exists(), f"shadowed input {mod}")
    out.mkdir()
    (out/"tmp").mkdir()
    reader = HERE / "Export.lean"
    report = dict(compiler=data["compilerId"], inputRecord=digest(old/"priors.json"),
                  codec=digest(codec/"Theseus/Framework/ProofData.olean"), reader=digest(reader),
                  candidates={})
    for name in ("Count","Reset"):
        label = name.lower()
        module = "Receipt"+name
        src = old / module
        rec = data["parents"][module]
        require(rec["version"] == 1 and digest(src/(module+".lean")) == rec["sourceId"] and
                digest(src/(module+".olean")) == rec["objectId"] and
                digest(src/rec["receipt"]) == rec["receiptId"], "different parent inputs")
        require(not (codec/(module+".olean")).exists(), "shadowed parent")
        code = f"import {module}\n".encode() + reader.read_bytes()
        search = os.pathsep.join([str(codec),str(src),data["search"]])
        raw = run(out,label,out,[lean,"-j1","--stdin"],search,code,THESEUS_ORIGINAL=label)
        node = json.loads(raw)
        require(node["schema"] == "theseus.local-export/1" and node["parent"] == rec["decl"]
                and node["owner"] == module and node["source"]["capturedDeBruijn"] == [1]
                and node["source"]["path"] == ["lambda.body","lambda.body","let.value"]
                and node["rejectedControls"] == ["ambiguous","extra binder","detached"],
                "wrong provenance")
        dag = out / (label+".dag.json")
        tag, rows = json.loads(dag.read_bytes())
        require(tag == "theseus.expr.1" and rows[-1][0] == "lam" and
                node["bytes"] == dag.stat().st_size <= 4 * 1024 * 1024, "unsupported output")
        report["candidates"][label] = dict(node, rows=len(rows), sha256=digest(dag))
        print("Extracted",rec["decl"],len(rows),"rows",node["bytes"],"bytes", flush=True)
    write(out/"export.json", report)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in ("old","codec","out"):
        parser.add_argument(key,type=Path)
    args = parser.parse_args()
    export(args.old.resolve(strict=True),args.codec.resolve(strict=True),args.out.resolve())

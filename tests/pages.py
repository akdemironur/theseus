"""Stage and check the overview, guides and browsable sources."""
import argparse
import json
from hashlib import sha256
from html import escape
from html.parser import HTMLParser
from pathlib import Path
import re
import shutil
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "site"
EXAMPLE = ROOT / "examples/minivector"
ASSETS = {"notes.css", "overview.css", "mark.svg", "search.js"}
GUIDES = {
    "guide.html": "Verify a function from CMake",
    "proof.html": "Two agents prove binary search",
    "search.html": "Run the search proof",
    "vision.html": "Semantic leverage",
    "operations.html": "One contract, three searches",
    "vector.html": "Which references survive a failed copy?",
    "ownership.html": "Who can delete the integer?",
    "subset.html": "C++20 subset",
}
SOURCE_GROUPS = {
    "CMake selection and C++ frontend": [
        "examples/terminal/selection/client.cpp",
        "examples/terminal/selection/library files/values.hpp",
        "Theseus/Syntax.lean",
        "Theseus/Frontend/Project.lean",
        "Theseus/Frontend/Header.lean",
        "Theseus/Frontend/Types.lean",
        "Theseus/Frontend/Statements.lean",
        "tests/frontend.lean"
    ],
    "Binary search": [
        "examples/terminal/search/search.cpp",
        "examples/pilots/lower_bound/Spec.lean",
        "examples/pilots/lower_bound/Proof.lean",
        "examples/pilots/lower_bound/Counterexample.lean",
        "examples/pilots/lower_bound/SearchLoop.lean",
        "Theseus/Framework/ScalarCall.lean",
        "Theseus/Logic/SegmentSound.lean",
    ],
    "Three searches · same lower_bound specification": [
        "examples/terminal/search/CMakeLists.txt",
        "site/record/rank/search.cpp",
        "site/record/rank/Imported.lean",
        "site/record/rank/Proof.lean",
        "site/record/rank/Receipt.json",
        "site/record/binary/Imported.lean",
        "site/record/binary/Receipt.json",
        "site/record/stride/search.cpp",
        "site/record/stride/Imported.lean",
        "site/record/stride/Proof.lean",
        "site/record/stride/Receipt.json",
        "site/record/reads.py",
        "site/record/reads.json",
    ],
    "Search proof log · saved versions of Proof.lean": [
        "site/record/search/Imported.lean",
        "site/record/search/01-window.lean",
        "site/record/search/02-room.lean",
        "site/record/search/03-loop.lean",
        "site/record/search/04-midpoint.lean",
        "site/record/search/05-branches.lean",
        "site/record/search/06-named.lean",
        "site/record/search/Proof.lean",
        "site/record/search/Checks.txt",
        "site/record/search/Session.txt",
        "site/record/search/Receipt.json",
    ],
    "A first contract · choose(int)": [
        "site/record/choose/Imported.lean",
        "site/record/choose/Spec.lean",
        "site/record/choose/Proof.lean",
        "site/record/choose/Receipt.json",
        "Theseus/Framework/UnaryCall.lean",
    ],
    "Ownership transfer": [
        "examples/library/unique_int.hpp",
        "examples/pilots/release/Spec.lean",
        "examples/pilots/release/Proof.lean",
        "examples/pilots/release/Ownership.lean",
        "examples/pilots/release/Witness.lean",
    ],
    "Proof tools and examples": [
        "Theseus/Logic/Segment.lean",
        "Theseus/Library/Direct.lean",
        "Theseus/Terminal/Draft.lean",
        "Theseus/Terminal/Session.lean",
        "tests/terminal/debugger.py",
        "skills/theseus-verify/SKILL.md",
        "Theseus/Terminal/Feedback.lean",
    ],
    "Splitting a sorting proof": [
        "examples/terminal/tasks/flag/flag.cpp",
        "examples/pilots/dutch_flag/Spec.lean.in",
        "examples/pilots/dutch_flag/tasks.json",
        "examples/pilots/dutch_flag/TaskExchange.lean",
        "examples/pilots/dutch_flag/TaskPreserve.lean",
        "examples/pilots/dutch_flag/Proof.lean",
        "examples/pilots/dutch_flag/Counterexample.lean",
        "Theseus/Terminal/Tasks.lean",
        "tests/terminal/trust.py",
    ],
    "Model, interpreter and proof checker": [
        "Theseus/Machine.lean",
        "Theseus/Semantics.lean",
        "Theseus/Behavior.lean",
        "Theseus/RollbackTrace.lean",
        "scripts/Trust.lean"
    ]
}
REPO = "https://github.com/akdemironur/theseus"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def check_excerpt(origin, text, sources):
    # Ranges quote complete lines. Single lines can supply a subexpression.
    name, selection = origin.split(":")
    first, _, last = selection.partition("-")
    require(name in sources, f"Unstaged excerpt source {origin}")
    lines = sources[name].splitlines()
    region = lines[int(first) - 1:int(last or first)]
    source = " ".join(" ".join(region).split())
    snippet = " ".join(text.split())
    require(snippet and (snippet == source if last else snippet in source),
            f"Stale excerpt from {origin}")


class Page(HTMLParser):
    def __init__(self, html):
        super().__init__()
        self.ids = set()
        self.links = set()
        self.excerpts = []
        self.origin = None
        self.insertion = False
        self.feed(html)
        self.close()

    def handle_starttag(self, tag, attrs):
        if tag == "code":
            self.origin = dict(attrs).get("data-source")
            self.excerpt = []
        if tag == "ins":
            self.insertion = True
        for key, value in attrs:
            if key == "id":
                require(value and value not in self.ids, f"Empty or repeated ID {value}")
                self.ids.add(value)
            if key in ("href", "src"):
                require(value, f"Empty {key} on {tag}")
                self.links.add(value)

    def handle_data(self, data):
        if self.origin and not self.insertion:
            self.excerpt.append(data)

    def handle_endtag(self, tag):
        if tag == "ins":
            self.insertion = False
        if tag == "code" and self.origin:
            # Keep deletions and skip insertions to compare with the original source.
            self.excerpts.append((self.origin, "".join(self.excerpt)))
            self.origin = None


def check_links(output, sources):
    pages = {p.name: Page(p.read_text()) for p in output.glob("*.html")}
    files = {p.name for p in output.iterdir()}
    # The overview links to a source index. Follow imports and index links
    # transitively so that disconnected groups of files cannot pass.
    pending, seen = {"index.html"}, set()
    while pending:
        name = pending.pop()
        seen.add(name)
        if name not in pages:
            continue
        for origin, text in pages[name].excerpts:
            check_excerpt(origin, text, sources)
        for link in pages[name].links:
            target, _, anchor = link.partition("#")
            if target == REPO:
                continue
            if target.startswith(REPO + "/blob/master/"):
                path = ROOT / target.removeprefix(REPO + "/blob/master/")
                require(path.resolve().is_relative_to(ROOT) and path.is_file(), f"Missing source {link}")
                continue
            target = target or name
            require(target in files, f"Unstaged link {link} in {name}")
            if anchor:
                require(target in pages and anchor in pages[target].ids, f"Missing section {link}")
            if target not in seen:
                pending.add(target)
    require(files == seen, f"Unreachable from overview {sorted(files - seen)}")


def checked(path):
    require(path.resolve() == path and path.is_file() and path.stat().st_size, f"Bad input {path}")
    return path


def source_stem(path):
    # Keep MiniVector's original URLs when a pilot uses the same module names.
    shared = {"Spec.lean", "Proof.lean", "Witness.lean", "Counterexample.lean"}
    if path.name == "search.cpp" and path.parent.parent == SITE / "record":
        return f"{path.parent.name}-{path.name}"
    if path.parent != EXAMPLE and path.name in shared | {
            "Imported.lean", "Receipt.json", "CMakeLists.txt"}:
        return f"{path.parent.name}-{path.name}"
    return path.name


def source_link(path, label=None):
    return f'<a href="{escape(source_stem(path))}.html"><code>{escape(label or path.name)}</code></a>'


def source_index(names):
    cpp, proofs, tools, modules = [], [], [], []
    for name in names:
        if name.endswith((".cpp", ".hpp")):
            group = cpp
        elif re.fullmatch(r"M\d\d\w*\.lean", name):
            group = modules
        elif name.endswith(".lean"):
            group = proofs
        else:
            group = tools
        group.append(f"<li>{source_link(EXAMPLE / name)}</li>")
    groups = [(title, [f"<li>{source_link(ROOT / path, path)}</li>" for path in paths])
              for title, paths in SOURCE_GROUPS.items()]
    groups.extend([("MiniVector implementation and sample caller", cpp), ("Statement and proofs", proofs),
                   ("Build and replay", tools), ("Supporting Lean modules", modules)])
    sections = [f"<h2>{title}</h2><ul>{''.join(items)}</ul>" for title, items in groups]
    return "\n".join(sections)


def source_view(path, source, staged):
    imports = []
    if path.suffix == ".lean":
        for module in re.findall(r"^import ([\w.]+)\s*$", source, re.MULTILINE):
            # Different examples can each import their own Spec.lean.
            base = ROOT if module.startswith("Theseus.") else path.parent
            dependency = base / (module.replace(".", "/") + ".lean")
            if path.parent.name in {"search", "rank", "stride"} and module == "Spec":
                dependency = ROOT / "examples/pilots/lower_bound/Spec.lean"
            if dependency in staged:
                imports.append(source_link(dependency))
    lead = f"<p><code>{escape(str(path.relative_to(ROOT)))}</code></p>\n"
    if imports:
        lead += f"<p>Local imports · {', '.join(imports)}</p>\n"
    # Keep line numbers out of the text copied from the code block.
    lines = "".join(
        f'<span id="L{n}" class="source-line"><a href="#L{n}" class="line-number" '
        f'data-line="{n}" aria-label="Line {n}"></a>{escape(line, quote=False)}</span>'
        for n, line in enumerate(source.splitlines(keepends=True), 1)
    )
    return lead + f"<pre><code>{lines}</code></pre>"


def check_record(texts, case, spec, proof=None):
    # These are extracts from one run, not a portable approval or proof replay.
    receipt = json.loads(texts[f"{case}-Receipt.json"])
    lock, review, trust = (receipt[cmd] for cmd in ("lock", "review", "trust"))
    for key in ("target", "signature", "lock", "translation", "boundary"):
        require(lock[key] == review[key] == trust[key], f"{case}: inconsistent {key}")
    require(lock["status"] == "locked" and review["status"] == "reviewed" and
            trust["status"] == "verified" and trust["boundary"]["profile"] == "semantic" and
            trust["trust"]["replay"] == "empty-kernel" and not trust["goals"] and
            not trust["obligations"], f"{case}: incomplete record")
    require(trust["theorem"] == "App.result : App.Claim App.program", f"{case}: wrong theorem")
    for name, stem in [("Spec.lean", spec), ("Imported.lean", case), ("Proof.lean", proof or case)]:
        content = texts[f"{stem}-{name}"].encode("utf-8")
        require(sha256(content).hexdigest() == receipt["files"][name], f"{case}: stale {name}")
    require(receipt["files"]["Imported.lean"] == trust["translation"], f"{case}: wrong import")
    return receipt


def search_experiment(output, texts):
    # Match each receipt against exactly the files a visitor will download.
    # The binary run repeated the proof from the earlier two-agent log.
    bundle = {"Spec.lean": texts["lower_bound-Spec.lean"],
              "CMakeLists.txt": texts["search-CMakeLists.txt"],
              "reads.py": texts["reads.py"], "reads.json": texts["reads.json"]}
    results = []
    for case in ("rank", "binary", "stride"):
        proof = "search" if case == "binary" else case
        result = check_record(texts, case, "lower_bound", proof)
        results.append(result)
        cpp = texts["search.cpp" if case == "binary" else f"{case}-search.cpp"]
        require(sha256(cpp.encode()).hexdigest() == result["files"]["search.cpp"],
                f"{case}: stale C++")
        bundle[f"{case}/search.cpp"] = cpp
        bundle[f"{case}/Proof.lean"] = texts[f"{proof}-Proof.lean"]
        for name in ("Receipt.json", "Imported.lean"):
            bundle[f"{case}/record/{name}"] = texts[f"{case}-{name}"]
    for field in ("target", "signature", "boundary", "installation", "theorem"):
        require(all(r["trust"][field] == results[0]["trust"][field] for r in results),
                f"Searches disagree on {field}")
    for field in ("translation", "lock"):
        require(len({r["trust"][field] for r in results}) == 3, f"Searches share {field}")
    for name in ("search.cpp", "Proof.lean"):
        require(len({r["files"][name] for r in results}) == 3, f"Searches share {name}")
    # The article compares these exact passages across the three proofs.
    proofs = [bundle[f"{case}/Proof.lean"] for case in ("rank", "binary", "stride")]
    for start, end in (("private theorem before_answer", "\n\n"), ("theorem result :", "end App")):
        require(all(start in proof for proof in proofs) and
                len({proof.split(start, 1)[1].split(end, 1)[0] for proof in proofs}) == 1,
                f"Shared proof text changed at {start}")
    with ZipFile(output / "three-searches.zip", "w") as archive:
        for name, source in bundle.items():
            archive.writestr(ZipInfo("three-searches/" + name), source.encode(), ZIP_DEFLATED)


def read_diagram(texts):
    """The initial key works without JS. All samples come from reads.py."""
    data = json.loads(texts["reads.json"])
    values, samples = data["values"], data["samples"]
    methods = {"rank": "Full scan", "binary": "Binary", "stride": "Stride"}
    require(values == [2, 4, 5, 7, 7, 7, 9, 12] and list(samples) == ["2", "5", "7", "8", "13"],
            "Update the sample explanations alongside the read diagram")
    require(samples["7"]["stride"] == [7, 3, 1, 3, 2, 3] and samples["13"]["stride"] == [7],
            "Unexpected stride examples")
    for key, sample in samples.items():
        answer = next((i for i, x in enumerate(values) if x >= int(key)), len(values))
        require(sample["answer"] == answer, f"Wrong recorded answer for {key}")
        for method in methods:
            require(all(0 <= i < len(values) for i in sample[method]), f"Invalid {method} read")
    first = samples["7"]
    keys = "".join(f'<button aria-pressed="{str(key == "7").lower()}">{int(key)}</button>'
                   for key in samples)
    heads = "".join(f'<th scope="col"><small>{i}</small><b>{x}</b></th>'
                    for i, x in enumerate([*values, "end"]))
    rows = []
    for method, title in methods.items():
        reads = first[method]
        counts = [reads.count(i) for i in range(len(values) + 1)]
        cells = "".join(f'<td aria-label="{n} {"read" if n == 1 else "reads"}">{"●" * n}</td>'
                        for n in counts)
        rows.append(f'<tr data-method="{method}"><th scope="row">'
                    f'<a href="operations.html#{method}">{title}</a>'
                    f'<small>{len(reads)} reads</small></th>{cells}</tr>')
    columns = "".join('<col class="answer">' if i == first["answer"] else '<col>'
                      for i in range(len(values) + 1))
    return (f'<div id="keys" hidden role="group" aria-label="Search key">Key {keys}</div>'
            '<noscript>Key 7</noscript>'
            f'<table aria-label="Array reads by index" data-samples="{escape(json.dumps(samples))}">'
            f'<colgroup><col>{columns}</colgroup><thead><tr>'
            f'<th><small>Index</small>Value</th>{heads}</tr></thead>'
            f'<tbody>{"".join(rows)}</tbody></table>')


def stage(output):
    output.mkdir(parents=True)
    for name in sorted(ASSETS):
        shutil.copyfile(checked(SITE / name), output / name)
    # Staging uses saved sources and receipts. It needs no SDK or proof replay.
    template = checked(SITE / "page.html").read_text()
    names = sorted(p.name for p in EXAMPLE.iterdir() if p.suffix in {".cpp", ".hpp", ".lean", ".py"})
    names.append("CMakeLists.txt")
    index = template.format(name="Source index", kind="source-index", content=source_index(names))
    (output / "sources.html").write_text(index, encoding="utf-8")
    sources = [ROOT / p for group in SOURCE_GROUPS.values() for p in group]
    staged = [EXAMPLE / name for name in names] + sources
    texts = {}
    for path in staged:
        stem = source_stem(path)
        require(stem not in texts, f"Duplicate source page name {stem}")
        source = checked(path).read_text(encoding="utf-8")
        texts[stem] = source
        html = template.format(name=escape(path.name), kind="source-view", content=source_view(path, source, staged))
        (output / (stem + ".html")).write_text(html, encoding="utf-8")
    search_experiment(output, texts)
    for name in ["index.html", *GUIDES]:
        html = checked(SITE / name).read_text()
        if name == "index.html":
            html = html.replace("{{reads}}", read_diagram(texts))
        else:
            html = template.format(name=GUIDES[name], kind="guide", content=html)
        (output / name).write_text(html, encoding="utf-8")
    check_record(texts, "search", "lower_bound")
    check_record(texts, "choose", "choose")
    # These are the exact versions that can be used for the two local exercises.
    for name in ("choose-Spec.lean", "choose-Proof.lean", "06-named.lean", "search-Proof.lean"):
        (output / name).write_text(texts[name], encoding="utf-8")
    check_links(output, texts)
    print(f"Checked the overview, excerpts, guides, links, {len(names)} MiniVector files "
          f"and {len(sources)} Theseus files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, help="new directory to retain for deployment")
    args = parser.parse_args()
    if args.output:
        stage(args.output)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            stage(Path(tmp) / "pages")

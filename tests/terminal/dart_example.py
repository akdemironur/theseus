"""Check the Dart example, its download and the instructions readers run."""
import argparse
from hashlib import sha256
from html.parser import HTMLParser
from io import BytesIO
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[2]
SITE = ROOT / "site"
ZIP = SITE / "dart.zip"
FILES = (
    "CMakeLists.txt", "LICENSE", "main.cpp", "SOURCES.md", "platform/AUTHORS", "platform/LICENSE",
    "platform/assert.h", "platform/floating_point.h", "platform/globals.h",
    "platform/utils.h", "platform/utils_linux.h",
)
REQUIRED = set("install build select spec lock session questions proof before fix refresh after".split())


def archive():
    output = BytesIO()
    with ZipFile(output, "w") as package:
        for name in FILES:
            # Stored entries and ZipInfo's 1980 timestamp make the bytes reproducible.
            entry = ZipInfo(name)
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            source = ROOT if name == "LICENSE" else ROOT / "examples/dart"
            package.writestr(entry, (source / name).read_bytes())
    return output.getvalue()


def add(blocks, key, text):
    if not key or not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_-]*", key) or not text.strip():
        raise ValueError(f"Invalid or empty Dart block {key!r}")
    if key in blocks:
        raise ValueError(f"Duplicate Dart block {key}")
    blocks[key] = text.rstrip() + "\n"


def walkthrough_blocks():
    blocks = {}
    lines = iter((ROOT / "docs/DartWalkthrough.md").read_text().splitlines())
    for line in lines:
        if "<!-- dart:" not in line:
            continue
        marker = re.fullmatch(r"<!-- dart:(\S+) -->", line)
        if not marker or not re.fullmatch(r"```(bash|lean|cpp|jsonl)", next(lines, "")):
            raise ValueError(f"Expected a fenced code block after {line}")
        body = []
        for line in lines:
            if line == "```":
                break
            body.append(line)
        else:
            raise ValueError(f"Unclosed Dart block {marker[1]}")
        add(blocks, marker[1], "\n".join(body))
    return blocks


class Page(HTMLParser):
    def __init__(self):
        super().__init__()
        self.blocks = {}
        self.body = None

    def handle_starttag(self, tag, attrs):
        if tag == "pre" and "data-dart" in dict(attrs):
            if self.body is not None:
                raise ValueError("Nested Dart blocks")
            self.key = dict(attrs)["data-dart"]
            self.body = []

    def handle_data(self, data):
        if self.body is not None:
            self.body.append(data)

    def handle_endtag(self, tag):
        if tag == "pre" and self.body is not None:
            add(self.blocks, self.key, "".join(self.body))
            self.body = None


def check(data):
    if ZIP.read_bytes() != data:
        raise ValueError("Stale dart.zip. Run python3 tests/terminal/dart_example.py --write-zip")
    html = (SITE / "dart/index.html").read_text()
    published = data + b"".join(path.read_bytes() for path in SITE.rglob("*.html"))
    stale = rb"boost\.spirit|strict_ischar|sevenbit|catalog\.zip|[/\\](home|users)[/\\]|\.codex[/\\]"
    if "catalog" in html.lower() or (SITE / "catalog/catalog.zip").exists() or re.search(stale, published, re.I):
        raise ValueError("Previous walkthrough or personal working directory in published files")
    page = Page()
    page.feed(html)
    page.close()
    blocks = walkthrough_blocks()
    if page.body is not None:
        raise ValueError(f"Unclosed Dart block {page.key} in site")
    missing = (REQUIRED | blocks.keys() | page.blocks.keys()) - (blocks.keys() & page.blocks.keys())
    if missing:
        raise ValueError(f"Missing Dart blocks in docs/DartWalkthrough.md or site/dart/index.html: {sorted(missing)}")
    for key in blocks:
        if blocks[key] != page.blocks[key]:
            raise ValueError(f"docs/DartWalkthrough.md and site/dart/index.html differ in Dart block {key}")
    old = (ROOT / "examples/dart/platform/utils.h").read_bytes()
    new = old.replace(b"    return (x & (x - 1)) == 0;\n", blocks["fix"].encode())
    if sha256(old).hexdigest() != "cded136d84de4dd89854ca50e217d34ff06ef36301fcb050ba6a5b7f2e1e740d":
        raise ValueError("Unexpected Dart header before the fix")
    if sha256(new).hexdigest() != "1c5b53ba87a32470ea189aed12dfc481fafe13ba879442236c5452c0a7a9b1b3":
        raise ValueError("The documented fix does not reproduce Dart's corrected header")
    return blocks


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--write-zip", action="store_true", help="Rebuild only site/dart.zip")
    actions.add_argument("--extract", type=Path, help="Write checked instructions to this directory")
    args = parser.parse_args()
    data = archive()
    if args.write_zip:
        ZIP.write_bytes(data)
    else:
        blocks = check(data)
        if args.extract:
            args.extract.mkdir(parents=True, exist_ok=True)
            for key, text in blocks.items():
                (args.extract / key).write_text(text)
        print(f"Checked {len(FILES)} Dart files and {len(blocks)} matching code blocks")

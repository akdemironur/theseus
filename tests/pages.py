"""Stage the Theseus overview with its actual C++ and Lean sources."""
import argparse
from html import escape
from html.parser import HTMLParser
from pathlib import Path
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from spec import expand

SITE = ROOT / "site"
EXAMPLE = ROOT / "examples/pilots/overlap"
ASSETS = {"index.html", "theseus.css", "vessel.svg"}
SOURCES = {"move_range.cpp", "Spec.lean", "Proof.lean", "Counterexample.lean"}
REPO = "https://github.com/akdemironur/theseus"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


class Page(HTMLParser):
    def __init__(self, html):
        super().__init__()
        self.ids = set()
        self.links = set()
        self.feed(html)
        self.close()

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if key == "id":
                require(value and value not in self.ids, f"Empty or repeated ID {value}")
                self.ids.add(value)
            if key in ("href", "src"):
                require(value, f"Empty {key} on {tag}")
                self.links.add(value)


def check_links(output):
    pages = {p.name: Page(p.read_text()) for p in output.glob("*.html")}
    files = {p.name for p in output.iterdir()}
    missing = files - {"index.html"} - pages["index.html"].links
    require(not missing, f"Unlinked from overview {sorted(missing)}")
    for name, page in pages.items():
        for link in page.links:
            if link == REPO:
                continue
            if link.startswith(REPO + "/blob/master/"):
                path = ROOT / link.removeprefix(REPO + "/blob/master/")
                require(path.resolve().is_relative_to(ROOT) and path.is_file(), f"Missing source {link}")
                continue
            target, _, anchor = link.partition("#")
            target = target or name
            require(target in files, f"Unstaged link {link} in {name}")
            if anchor:
                require(target in pages and anchor in pages[target].ids, f"Missing section {link}")


def checked(path):
    require(path.resolve() == path and path.is_file() and path.stat().st_size, f"Bad input {path}")
    return path


def stage(output):
    output.mkdir(parents=True)
    for name in sorted(ASSETS):
        shutil.copyfile(checked(SITE / name), output / name)
    # Publish the same expanded statement as the installed example runner.
    template = checked(SITE / "source.html").read_text()
    for name in sorted(SOURCES):
        if name == "Spec.lean":
            source = expand(checked(EXAMPLE / "Spec.lean.in").read_text())
        else:
            source = checked(EXAMPLE / name).read_text()
        html = template.format(name=name, source=escape(source, quote=False))
        (output / (name + ".html")).write_text(html, encoding="utf-8")
    check_links(output)
    print("Checked the overview, its links and the four example files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, help="new directory to retain for deployment")
    args = parser.parse_args()
    if args.output:
        stage(args.output)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            stage(Path(tmp) / "pages")

"""Stage the public allowlist, then check links and downloads in the staged copy."""
import argparse
from hashlib import sha256
from html.parser import HTMLParser
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import unquote, urljoin, urlsplit
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
BASE = "https://akdemironur.github.io/theseus/"
ARCHIVE = "fe4cee39cd5c8c4568048d37e15b8c733781ac5e"
ARTICLES = ["alpha", "order", "parentheses"]
DOWNLOADS = ["parentheses/proofs.zip", "parentheses/orbit.gif"]
FILES = {"index.html", "style.css", "article.css", "catalog/index.html", *DOWNLOADS}
if (ROOT / "site/app.js").is_file():
    FILES.add("app.js")
for article in ARTICLES:
    FILES.update([f"{article}/index.html", f"{article}/{article}.css", f"{article}/{article}.js"])


def require(condition, reason):
    if not condition:
        raise SystemExit(reason)


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.ids = set()
        self.links = []
        self.feed(path.read_text())
        self.close()

    def handle_starttag(self, tag, attrs):
        fields = dict(attrs)
        if "id" in fields:
            name = fields["id"]
            require(name and name not in self.ids, f"Missing or duplicate ID {name}")
            self.ids.add(name)
        for key in ("href", "src", "poster"):
            if key in fields:
                self.links.append(fields[key])
        if tag == "meta" and fields.get("http-equiv", "").lower() == "refresh":
            self.links.append(fields["content"].split("url=", 1)[1])


def historical(path):
    return subprocess.check_output(["git", "show", f"{ARCHIVE}:{path}"], cwd=ROOT)


def check_repo_link(url, source):
    path = unquote(url.path).removeprefix("/akdemironur/theseus/").rstrip("/")
    kind, revision, target = path.split("/", 2)
    require(kind in ("tree", "blob"), f"Unknown repository link in {source}: {url.geturl()}")
    if revision == ARCHIVE:
        actual = subprocess.check_output(
            ["git", "cat-file", "-t", f"{ARCHIVE}:{target}"], text=True, cwd=ROOT
        ).strip()
        require(actual == kind, f"Expected {kind} at {target}")
    else:
        require(revision == "master" and source == "index.html", f"Unpinned article link {url.geturl()}")
        local = ROOT / target
        require(local.is_dir() if kind == "tree" else local.is_file(), f"Missing {target}")
    if url.fragment and target.endswith(".md"):
        data = historical(target) if revision == ARCHIVE else (ROOT / target).read_bytes()
        headings = re.findall(r"^#+ (.+)$", data.decode(), re.M)
        slugs = {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}
        require(unquote(url.fragment) in slugs, f"Missing heading in {target}: {url.fragment}")


def check_links(staged):
    pages = {name: Page(staged / name) for name in FILES if name.endswith(".html")}
    referenced = set()
    for name in sorted(FILES):
        links = []
        if name in pages:
            links = pages[name].links
        elif name.endswith(".css"):
            links = re.findall(r"""url\(['"]?([^'")]+)""", (staged / name).read_text())
        for href in links:
            require(href, f"Empty link in {name}")
            url = urlsplit(urljoin(BASE + name, href))
            if url.hostname == "github.com" and url.path.rstrip("/").startswith("/akdemironur/theseus/"):
                check_repo_link(url, name)
            if url.hostname != urlsplit(BASE).hostname:
                require(url.scheme == "https", f"Unexpected URL in {name}: {href}")
                continue
            require(url.path.startswith("/theseus/"), f"Link leaves project in {name}: {href}")
            target = unquote(url.path.removeprefix("/theseus/"))
            if not target or target.endswith("/"):
                target += "index.html"
            require(target in FILES, f"Unstaged link in {name}: {href}")
            if url.fragment:
                require(target in pages and unquote(url.fragment) in pages[target].ids,
                        f"Missing fragment in {name}: {href}")
            if name != target:
                referenced.add(target)
    missing = FILES - referenced - {"catalog/index.html"}  # legacy redirect
    require(not missing, f"Unlinked Pages files: {sorted(missing)}")


def check_downloads(staged):
    for name in DOWNLOADS:
        require((staged / name).read_bytes() == historical(f"site/{name}"), f"Changed download: {name}")
    with ZipFile(staged / "parentheses/proofs.zip") as archive:
        sums = archive.read("parentheses/SHA256SUMS").decode().splitlines()
        for line in sums:
            digest, path = line.split("  ", 1)
            require(sha256(archive.read("parentheses/" + path)).hexdigest() == digest,
                    f"Failed proof archive checksum for {path}")
        require(len(sums) + 1 == len(archive.namelist()), "Incomplete proof checksums")


def stage(output):
    output.mkdir(parents=True)
    for name in sorted(FILES):
        src = ROOT / "site" / name
        require(src == src.resolve() and src.is_file() and src.stat().st_size,
                f"Missing, linked or empty Pages file: {name}")
        dest = output / name
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes(src.read_bytes())
        if name.endswith(".js"):
            subprocess.run(["node", "--check", dest], check=True)
    check_links(output)
    check_downloads(output)
    subprocess.run(["node", ROOT / "tests/alpha.cjs"], check=True)
    print(f"Checked {len(FILES)} staged files, including all article links and proof downloads.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, help="new directory to retain for deployment")
    args = parser.parse_args()
    if args.output:
        stage(args.output)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            stage(Path(tmp) / "pages")

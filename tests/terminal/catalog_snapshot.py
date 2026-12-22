"""Check the static Catalog downloads before running the example or staging Pages."""
from base64 import b64decode
from gzip import decompress
import json
from pathlib import Path
import re
from zipfile import ZipFile


def check():
    site = Path(__file__).resolve().parents[2] / "site"
    catalog = site / "catalog"
    page = (catalog / "index.html").read_bytes()
    encoded, = re.findall(rb'<script id="pack" type="application/octet-stream">([^<]+)</script>', page)
    raw = decompress(b64decode(encoded, validate=True))
    for data in ((site / "index.html").read_bytes(), page, raw):
        # Boost itself uses the relative include path boost/spirit/home/support.
        if re.search(rb'(?<![\w/])/(?:home|Users)/|\.codex/', data):
            raise ValueError("Personal working directory in the published walkthrough")

    files = json.loads(raw)["files"]
    prefix = "catalog/initial/"
    starter = {key.removeprefix(prefix): value.encode() for key, value in files.items()
               if key.startswith(prefix)}
    if not {"CMakeLists.txt", "LICENSE", "vendor/LICENSE_1_0.txt", "src/catalog.cpp"} <= starter.keys():
        raise ValueError("Missing project inputs or licenses")
    with ZipFile(catalog / "catalog.zip") as archive:
        if sorted(archive.namelist()) != sorted(starter):
            raise ValueError("Catalog archive and recorded project have different file lists")
        for name, expected in starter.items():
            if Path(name).is_absolute() or ".." in Path(name).parts or archive.read(name) != expected:
                raise ValueError(f"Invalid or changed Catalog entry {name}")
    print(f"Catalog archive matches all {len(starter)} recorded inputs")


if __name__ == "__main__":
    check()

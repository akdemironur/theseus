"""Fail closed on proof shortcuts, including words in unreviewed strings.

The original raw scan also encounters diagnostics, documentation and the
name of a traversal fixture. Inspect each hit. Never discard an entire line,
comment or string, since Lean interpolation can contain arbitrary terms.
"""
from hashlib import sha256
from pathlib import Path
import re


FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|partial|unsafe|axiom|native_decide|implemented_by|ofReduceBool|ofReduceNat)\b"
)
# Exact reviewed non-code words indexed by source, digest and line. A change
# even outside the line (for example, closing a comment) invalidates review.
# The four axiom messages report an unsupported assumption. The runner
# matches a compiler diagnostic. All remaining entries are comments.
REVIEWED = {
    "Theseus/Framework/AuxiliaryMode.lean": (
        "5aa5e0734caea26dc6f01c10b344d4619bf94f96f29d984c986f25bcf5841558", {38: "axiom"}),
    "Theseus/Framework/Pure.lean": (
        "e7099d7287253d9b4d433099a0114e996a522efa4aca6c49f898ceeea529a3a8", {13: "partial"}),
    "Theseus/Framework/SpatialPlan.lean": (
        "6be616b08cad565ba2fb583ab4dabfed9c2c403fb02062a1e30d5f98973d67ce", {405: "partial"}),
    "Theseus/Framework/SpecCheckMode.lean": (
        "33a21ec4f580fd83128e60a8e0893391012858c917aac939ea7739f52fdce483", {42: "axiom"}),
    "tests/framework/invoke/One.lean": (
        "4c95f67a1cf77bad7823fbabfd51a2510616f3a68b8a0d5e7e451645429df9fd", {4: "partial",48: "sorry"}),
    "tests/framework/maintenance/MaintenanceTrace.lean": (
        "8605ca832b11a092e296d606ea85dfd49ebf89460d34726d866029ab2df9d2a6", {93: "axiom"}),
    "tests/framework/pair/EqualResults.lean": (
        "f4df9f794467818acb84060b0b60b19d55d09a08b76fb9e9edfc71e9aac062e7", {90: "admit"}),
    "tests/framework/proofdata-export/Export.lean": (
        "d09a182cd3f580a231deafb49cc91622e148d4f1ca030d0b50bd496f3c21e697", {153: "axiom"}),
    "tests/framework/protocol/ProtocolCompressed.lean": (
        "4fb8b94e004a9daeed63458e8ca48117204c402b5ca4eaca0c4641d9909f61ad", {42: "partial"}),
    "tests/framework/ranked/RankAudit.lean": (
        "5ed6a172400f7885354520a1f1d31849cbb3bf20bdf9a8156967df63305b2040", {50: "admit"}),
    "tests/framework/residual/ResidualControls.lean": (
        "d7c1c17ead5d6dbbdbce566f8292f9866d8c9b9c5ed2a1c2446c5d0e1444862a", {41: "admit"}),
    "tests/framework/synthesis/RemoveMode.lean": (
        "1e147812b97ac9300f63622841e42db374175a8706d001bac0a12d3b5927b7f3", {3: "partial"}),
    "tests/framework/views/DirectControls.lean": (
        "aebd0be5ce0237d1b06316a1e4c49ba52714b5269c23c16d70bb329852875930", {4: "partial"}),
}

# These occurrences are name components or literal file names in the
# native translation. They cannot be stand-alone declaration modifiers.
MODULE = re.compile(r"(?:^import |`)tests\.framework\.(partial)\.[A-Z]\w*\b")
HEADER = re.compile(r'(?:^-- tests/framework/(partial)/list\.hpp SHA256 [a-f0-9]{64}$'
                    r'|atLoc := "tests/framework/(partial)/list\.hpp:\d+:\d+"'
                    r'|^\s*(?:⟨\[)?\("tests/framework/(partial)/list\.hpp",$)')


def forbidden(source: Path, text: str):
    """Return the first unaccounted-for word, with its one-based line."""
    if not FORBIDDEN.search(text):
        return None
    key = source.as_posix()
    pin, notes = REVIEWED.get(key, (None, {}))
    if notes and sha256(text.encode()).hexdigest() != pin:
        notes = {}
    for number, line in enumerate(text.split("\n"), 1):
        for hit in FORBIDDEN.finditer(line):
            if notes.get(number) == hit[0]:
                continue
            if hit[0] == "partial" and source.is_relative_to("tests/framework"):
                if any(m.span(1) == hit.span() for m in MODULE.finditer(line)):
                    continue
                if key == "tests/framework/partial/Library.lean" and any(
                        hit.span() in (m.span(1), m.span(2), m.span(3)) for m in HEADER.finditer(line)):
                    continue
            return number, hit[0]
    return None

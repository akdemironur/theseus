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
# Exact non-executing hits. Locations are one-based (line, column).
# Each review is specific to these source bytes. The quoted Lean names
# in audit modules are exclusion lists. Other sites are comments,
# diagnostics or comparisons against compiler diagnostic text.
REVIEWED = {
    "Theseus/Framework/AuxiliaryBinary.lean": (
        "5efe73c086bda547e2a4294cbbd207430c09c8bc86458bf8426ef6dc040040c1",
        {(169, 33): "axiom"}),
    "Theseus/Framework/AuxiliaryMode.lean": (
        "5aa5e0734caea26dc6f01c10b344d4619bf94f96f29d984c986f25bcf5841558",
        {(38, 54): "axiom"}),
    "Theseus/Framework/Pure.lean": (
        "e7099d7287253d9b4d433099a0114e996a522efa4aca6c49f898ceeea529a3a8",
        {(13, 20): "partial"}),
    "Theseus/Framework/SpatialPlan.lean": (
        "6be616b08cad565ba2fb583ab4dabfed9c2c403fb02062a1e30d5f98973d67ce",
        {(405, 62): "partial"}),
    "Theseus/Framework/SpecCheckMode.lean": (
        "4f47c12f3ae38c236cb2c69190b760320efb2129d509add1fa373028c3129fec",
        {(49, 61): "axiom"}),
    "tests/framework/discovery/DiscoveryAudit.lean": (
        "5ec6c429e20b81b38cbbcf551c126db1458e9984aa438ce19539d033765c6218",
        {(219, 48): "ofReduceBool", (219, 68): "ofReduceNat"}),
    "tests/framework/discovery/regions/RegionZones.lean": (
        "8b71e8cb4c12a6d1d593f11dd5b0406a3b737151d07405223e5d335025f599e7",
        {(29, 25): "partial"}),
    "tests/framework/discovery/strong/StrongAudit.lean": (
        "811527cae3ca5c35faba7542fd0a4a58b8b0dd9acc34a4dc42e1b1270ec3ad83",
        {(126, 64): "ofReduceBool"}),
    "tests/framework/edits/SharedPolicyAudit.lean": (
        "cb6a2b0f1a2b6bb19159c7ba2642ddaddb9c0748630aad1c501390d1e3f1e28e",
        {(40, 47): "ofReduceBool", (40, 66): "ofReduceNat", (51, 48): "ofReduceBool", (51, 68): "ofReduceNat"}),
    "tests/framework/invoke/One.lean": (
        "4c95f67a1cf77bad7823fbabfd51a2510616f3a68b8a0d5e7e451645429df9fd",
        {(4, 27): "partial", (48, 45): "sorry"}),
    "tests/framework/invoke/active/One.lean": (
        "44b9fe37bc5f0b2d93db6aed6cb7c8143841f1d21e63fd69aaf37d39e2a9c4cb",
        {(4, 27): "partial", (48, 45): "sorry"}),
    "tests/framework/maintenance/MaintenanceTrace.lean": (
        "8605ca832b11a092e296d606ea85dfd49ebf89460d34726d866029ab2df9d2a6",
        {(93, 32): "axiom"}),
    "tests/framework/mutable/AuditMutable.lean": (
        "e302655bb216803189b26f644eb543aa0b310ed403184e4c90cb06a64ddf515d",
        {(169, 50): "ofReduceBool", (169, 70): "ofReduceNat"}),
    "tests/framework/mutable/Consumer.lean": (
        "9f9719ba1eb7928fbda9ff820cd43589f2a524c09fe8bdf636632d6b3803b1b9",
        {(35, 78): "ofReduceBool", (36, 23): "ofReduceNat"}),
    "tests/framework/pair/EqualResults.lean": (
        "f4df9f794467818acb84060b0b60b19d55d09a08b76fb9e9edfc71e9aac062e7",
        {(90, 57): "admit"}),
    "tests/framework/proofdata-export/Export.lean": (
        "d09a182cd3f580a231deafb49cc91622e148d4f1ca030d0b50bd496f3c21e697",
        {(153, 84): "axiom"}),
    "tests/framework/protocol/ProtocolCompressed.lean": (
        "4fb8b94e004a9daeed63458e8ca48117204c402b5ca4eaca0c4641d9909f61ad",
        {(42, 30): "partial"}),
    "tests/framework/ranked/ModuleCost.lean": (
        "af0f2900d64c4086d1d2c40a872880b8100997f3b69c2d692f775bdf21bcf867",
        {(84, 19): "unsafe", (84, 27): "partial"}),
    "tests/framework/ranked/RankAudit.lean": (
        "5ed6a172400f7885354520a1f1d31849cbb3bf20bdf9a8156967df63305b2040",
        {(50, 49): "admit"}),
    "tests/framework/residual/ResidualControls.lean": (
        "d7c1c17ead5d6dbbdbce566f8292f9866d8c9b9c5ed2a1c2446c5d0e1444862a",
        {(41, 27): "admit"}),
    "tests/framework/residual/ResidualCostAudit.lean": (
        "9d795eb1e8cbe17b1b4ab86dbf121dc1a63bb85afa9e76917350af96e13bf664",
        {(32, 62): "ofReduceBool", (32, 82): "ofReduceNat", (59, 84): "ofReduceBool", (59, 104): "ofReduceNat"}),
    "tests/framework/residual/ResidualEraseAudit.lean": (
        "5bce48f0218d6a19882465bf3e47472d7f95998fcbc5de572d7342fb84aa378d",
        {(15, 82): "ofReduceBool", (16, 11): "ofReduceNat"}),
    "tests/framework/residual/ResidualQueueAudit.lean": (
        "4b9803c51ede12840e3a05725355fd973e903478562eefa982cf44f0bfd95ca1",
        {(93, 83): "ofReduceBool", (94, 11): "ofReduceNat"}),
    "tests/framework/residual/ResidualQueueChecks.lean": (
        "0adee934f419f26e3321c7d58cb3d0ee2fb6f2ce56f0eb5332d7cd8c947bad39",
        {(66, 81): "ofReduceBool", (67, 11): "ofReduceNat"}),
    "tests/framework/scalar-auto/AuditInference.lean": (
        "6c48a419ccd8e616558cea7a1ca572b600bd1b937743265fff6cbcf2f3aa818a",
        {(118, 64): "ofReduceBool"}),
    "tests/framework/synthesis/AuxiliaryTreeCellsAudit.lean": (
        "4e2e008ab78e15cd7da7ad4030970fa2329b004472a5a5d545dcf2081d2354fe",
        {(18, 34): "ofReduceBool", (18, 53): "ofReduceNat"}),
    "tests/framework/synthesis/RemoveMode.lean": (
        "1e147812b97ac9300f63622841e42db374175a8706d001bac0a12d3b5927b7f3",
        {(3, 38): "partial"}),
    "tests/framework/views/DirectControls.lean": (
        "aebd0be5ce0237d1b06316a1e4c49ba52714b5269c23c16d70bb329852875930",
        {(4, 63): "partial"}),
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
            if notes.get((number, hit.start() + 1)) == hit[0]:
                continue
            if hit[0] == "partial" and source.is_relative_to("tests/framework"):
                if any(m.span(1) == hit.span() for m in MODULE.finditer(line)):
                    continue
                if key == "tests/framework/partial/Library.lean" and any(
                        hit.span() in (m.span(1), m.span(2), m.span(3)) for m in HEADER.finditer(line)):
                    continue
            return number, hit[0]
    return None

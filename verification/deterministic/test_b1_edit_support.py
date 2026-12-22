"""Inert temporary files only. No project imports, tools or real inventories."""
from copy import deepcopy
from dataclasses import replace
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
try:
    import b1_edit_support as b
finally:
    sys.path.pop(0)


def put(path, data, *, executable=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    path.chmod(0o755 if executable else 0o644)
    return sha256(data).hexdigest()


class Inventory(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("no process")))
        base = self.base = Path(self.enterContext(TemporaryDirectory()))
        root = base / "dev"
        prefix = base / "tools" / "leanprover--lean4---v4.37.1"
        clang = base / "clang++-22"
        put(base / "compiler", b"mock", executable=True)
        clang.symlink_to("compiler")
        self.request = b.Request("a"*64, "b"*64, "c"*64, 100, root, prefix, base/"python", clang)
        tools = [root / b.CLI, base/"python", *(prefix/"bin"/n for n in ("lean", "lake", "leanchecker"))]
        for path in tools:
            put(path, path.name.encode(), executable=True)
        self.inputs = ["examples/unit.cpp", "verification/reader.py"]
        files = {}
        self.src = dict(commit="d"*40, tree="e"*40, files=files)
        manifest = dict(packagesDir=".lake/packages", packages=[
            dict(name=n, subDir=s, rev=i*40)
            for (n,s),i in zip([("batteries",None),("Qq",None),("iris","Iris")],"123",strict=True)])
        for name in ["lean-toolchain","lakefile.toml","lake-manifest.json","Main.lean","Theseus.lean",
                     "Theseus/Logic.lean",*self.inputs]:
            data = {"lean-toolchain":b.LEAN.encode(), "lake-manifest.json":b.encode(manifest)}.get(name,b"invented")
            files[name] = dict(sha256=put(root/name,data),blob="f"*40,mode="100644",bytes=len(data))
        self.roots = b.roots_for(self.request)
        self.local = base / "trial/objects"
        self.staged, self.built = {}, {}
        self.lines = []
        for origin, names in {
            "system":["Init","Lean.Kernel"], "Theseus":["Main","Theseus","Theseus.Logic"],
            "Qq":["Qq"], "Batteries":["Batteries.Example"], "Iris":["Iris.BI"],
            "local":["RankCount","TrialImports"]}.items():
            for mod in names:
                rel = mod.replace(".", "/")
                folder = self.local if origin=="local" else self.roots[origin]
                imported = mod not in {"Main","Theseus"}
                if imported:
                    self.lines.append(f"{mod}\t{folder}/{rel}.olean\n")
                for ext in b.COMPANIONS if mod in {"Lean.Kernel","Theseus.Logic","RankCount"} else [".olean"]:
                    name = rel + ext
                    h = put(folder/name, b.PREFIX + name.encode())
                    if origin=="local":
                        self.built[name] = h
                    if imported and origin!="system" and mod!="TrialImports":
                        self.staged[name] = dict(path=origin+"/"+name, sha256=h)
        self.other = self.roots["system"] / "libSupport.so"
        put(self.other, b"dylib")
        self.raw = "".join(self.lines).encode()
        self.log = sha256(self.raw).hexdigest()
        self.record = b.describe(self.src,self.request,self.inputs)
        self.receipt = base / "approval/origin.json"
        self.pin = put(self.receipt,b.encode(self.record))

    def verify(self, *, req=None, source=None, before=105):
        return b.verify(self.receipt,self.pin,source or self.src,req or self.request,self.inputs,before_ns=before)

    def closure(self, inv, raw=None, *, blocked=(), staged=None, built=None):
        text = self.raw if raw is None else raw
        return inv.closure(text,sha256(text).hexdigest(),local=self.local,
                           built=self.built if built is None else built,
                           staged=self.staged if staged is None else staged,blocked=blocked)

    def test_full_slice(self):
        inv = self.verify()
        self.assertEqual(dict(inv.roots),self.roots)
        result = self.closure(inv)
        self.assertEqual(result["modules"],len(self.lines))
        self.assertEqual(result["origin"],self.pin)
        self.assertEqual(result["closure"],self.log)
        self.assertEqual(set(result["system"]),{"Init.olean",*("Lean/Kernel"+x for x in b.COMPANIONS)})
        self.assertFalse(result["system"].keys() & self.staged.keys())
        self.assertNotIn("TrialImports.olean",self.staged)
        self.assertEqual(inv.require_file("system",self.other),sha256(b"dylib").hexdigest())
        for name, row in self.record["tools"].items():
            self.assertEqual(inv.require_tool(name,Path(row["path"])),row["sha256"])
        with self.assertRaises(TypeError):
            inv.libraries["system"]["Init.olean"]="forged"

    def test_prepare_binding(self):
        inv=self.verify()
        expected={str(self.request.project / n):self.src["files"][n]["sha256"] for n in self.inputs}
        for name in ("lean","lake","leanchecker","theseus"):
            row=self.record["tools"][name]
            expected[row["path"]]=row["sha256"]
        prior={"OldGetter","RankCount","TrialImports","MeasuredCount"}
        inv.prerequisites(self.roots,expected,excluded=prior)
        with self.assertRaisesRegex(ValueError,"search path"):
            inv.prerequisites(dict(reversed(list(self.roots.items()))),expected,excluded=prior)
        with self.assertRaisesRegex(ValueError,"preparation inputs"):
            inv.prerequisites(self.roots,dict(expected,extra="1"*64),excluded=prior)
        with self.assertRaisesRegex(ValueError,"unexpected prior"):
            inv.prerequisites(self.roots,expected,excluded=prior | {"Iris.BI"})

    def test_shadow_approved_flat(self):
        put(self.local/"Qq.olean",b.PREFIX)
        with self.assertRaisesRegex(ValueError,"local shadow"):
            self.closure(self.verify(),built=b.files(self.local))

    def test_bad_local_companion(self):
        put(self.local/"Other.ir",b"unused")
        with self.assertRaisesRegex(ValueError,"unowned local"):
            self.closure(self.verify(),built=b.files(self.local))

    def test_external_pin_first(self):
        put(self.receipt,b"plaintext")
        with patch.object(b,"describe",side_effect=AssertionError("unexpected scan")):
            with self.assertRaisesRegex(ValueError,"untrusted origin"):
                self.verify()

    def test_wrong_review_pins_or_clocks(self):
        for field, val in dict(review="1"*64,seed="2"*64,build="3"*64,completed_ns=101).items():
            with self.subTest(field=field),self.assertRaises(ValueError):
                self.verify(req=replace(self.request,**{field:val}))
        for k in ("tree","commit"):
            with self.subTest(k=k),self.assertRaises(ValueError):
                self.verify(source=dict(self.src,**{k:"3"*40}))
        for t in (99,True):
            with self.assertRaises(ValueError):
                self.verify(before=t)

    def test_newly_self_pinned_wrong_claims(self):
        for change in [dict(schema="theseus.b1-current-build/1"),dict(review="1"*64),dict(extra=True),
                       dict(roots={"Theseus":"/unexpected"}),dict(libraries={}),dict(tools={}),
                       dict(sourceSha256="b"*64),dict(build="0"*64)]:
            self.pin = put(self.receipt,b.encode(dict(self.record,**change)))
            with self.subTest(k=list(change)),self.assertRaisesRegex(ValueError,"origin mismatch"):
                self.verify()

    def test_noncanonical_duplicate(self):
        data = b.encode(self.record)
        self.pin=put(self.receipt,b'{"tree":"extra",'+data[1:])
        with self.assertRaisesRegex(ValueError,"origin mismatch"):
            self.verify()

    def test_source_or_permissions(self):
        path=self.request.project / self.inputs[1]
        path.chmod(0o755)
        with self.assertRaisesRegex(ValueError,"source drift"):
            self.verify()
        put(path,b"changed")
        with self.assertRaisesRegex(ValueError,"source drift"):
            self.verify()

    def test_alternate_tools(self):
        inv=self.verify()
        clone=self.base/"identical"
        put(clone,b"mock",executable=True)
        with self.assertRaisesRegex(ValueError,"different tool"):
            inv.require_tool("clang++-22",clone)
        self.request.clang.unlink()
        self.request.clang.symlink_to(clone.name)
        with self.assertRaisesRegex(ValueError,"origin mismatch"):
            self.verify()

    def test_replaced_program(self):
        inv=self.verify()
        for name in ("lean","leanchecker","lake","python","theseus"):
            path=Path(self.record["tools"][name]["path"])
            original=path.read_bytes()
            put(path,b"replacement",executable=True)
            with self.subTest(name=name),self.assertRaises(ValueError):
                inv.require_tool(name,path)
            put(path,original,executable=True)

    def test_aliases_and_shadow(self):
        lib=self.roots["Theseus"]
        for link in ("hard","soft"):
            p=lib/"extra"
            if link=="soft":
                p.symlink_to(lib/"Main.olean")
            else:
                os.link(lib/"Main.olean",p)
            with self.subTest(link=link),self.assertRaises(ValueError):
                self.verify()
            p.unlink()
        put(self.roots["Qq"]/"Theseus/Logic.olean",b.PREFIX)
        with self.assertRaisesRegex(ValueError,"shadowed module"):
            self.verify()

    def test_untracked_or_wrong_format(self):
        obj=self.roots["Theseus"]/"MeasuredCount.olean"
        put(obj,b.PREFIX)
        with self.assertRaisesRegex(ValueError,"project object coverage"):
            self.verify()
        obj.unlink()
        put(self.roots["system"]/"Init.olean",b"bogus")
        with self.assertRaisesRegex(ValueError,"object format"):
            self.verify()

    def test_all_companions_after_handoff(self):
        inv=self.verify()
        for ns, stem in [("system","Lean/Kernel"),("Theseus","Theseus/Logic")]:
            for suffix in b.COMPANIONS:
                name=stem+suffix
                file=self.roots[ns]/name
                old=file.read_bytes()
                h=put(file,b.PREFIX+b"new")
                staged=deepcopy(self.staged)
                if name in staged:
                    staged[name]["sha256"]=h
                with self.subTest(origin=ns,companion=name),self.assertRaisesRegex(ValueError,"changed dependency"):
                    self.closure(inv,staged=staged)
                put(file,old)
        put(self.roots["system"]/"Init.ir.sig",b"added")
        with self.assertRaisesRegex(ValueError,"companion drift"):
            self.closure(inv)

    def test_lost_system_companion(self):
        inv=self.verify()
        (self.roots["system"]/"Lean/Kernel.olean.private").unlink()
        with self.assertRaisesRegex(ValueError,"companion drift"):
            self.closure(inv)

    def test_extra_file(self):
        inv=self.verify()
        extra=self.roots["Qq"]/"auxiliary.clo"
        put(extra,b"untracked")
        with self.assertRaisesRegex(ValueError,"changed dependency"):
            inv.require_file("Qq",extra)
        with self.assertRaisesRegex(ValueError,"origin mismatch"):
            self.verify()

    def test_crossed_origin_and_local_drift(self):
        inv=self.verify()
        with self.assertRaisesRegex(ValueError,"wrong origin"):
            inv.require_file("Iris",self.roots["Qq"]/"Qq.olean")
        put(self.local/"RankCount.ir",b"new")
        with self.assertRaisesRegex(ValueError,"different local objects"):
            self.closure(inv)

    def test_invalid_closure(self):
        inv=self.verify()
        for lines in [self.lines[:-1],self.lines[1:],self.lines+[self.lines[1]],
                      [s.replace("Lean.Kernel\t","Other\t") for s in self.lines],
                      [s.replace("/Theseus/Logic.", "/Theseus//Logic.") for s in self.lines]]:
            with self.assertRaises(ValueError):
                self.closure(inv,"".join(lines).encode())
        with self.assertRaisesRegex(ValueError,"closure name"):
            self.closure(inv,blocked={"RankCount"})
        with self.assertRaisesRegex(ValueError,"changed closure log"):
            inv.closure(self.raw+b"\n",self.log,local=self.local,built=self.built,
                        staged=self.staged,blocked=set())

    def test_bad_staged_rows(self):
        inv=self.verify()
        for key in ["Qq.olean","RankCount.ir","Theseus/Logic.olean.server"]:
            staged=deepcopy(self.staged)
            staged[key]["path"]="system/"+key
            with self.assertRaisesRegex(ValueError,"staged dependency mismatch"):
                self.closure(inv,staged=staged)
            del staged[key]
            with self.assertRaisesRegex(ValueError,"staged dependency mismatch"):
                self.closure(inv,staged=staged)


if __name__ == "__main__":
    unittest.main()

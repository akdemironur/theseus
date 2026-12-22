"""Process-free reader fixtures. No tests or plans are discovered or run at import."""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


def disallow_process(event, args):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(disallow_process)
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE),str(Path.cwd()/"verification/deterministic")]
import b1_driver_tests as t

ALPHA = t.BASE+"test_b1_alpha.py"
BETA = t.BASE+"test_b1_beta.py"
RAW = b'''import unittest
class T(unittest.TestCase):
    def test_z(self): pass
    def test_a(self):
        """First.
        Details."""
        pass
if __name__=="__main__":
    unittest.main()
'''
SINGLE = b'''import unittest
class Before(unittest.TestCase): pass
class After(Before):
    def test_check(self): pass
if __name__=="__main__":
    sys.addaudithook(disallow_process)
    unittest.main(verbosity=2)
'''
TESTS = {ALPHA:dict(sha256=t.c.digest(RAW),methods=[["T.test_a","First."],["T.test_z",None]]),
         BETA:dict(sha256=t.c.digest(SINGLE),methods=[["After.test_check",None]])}
A = b"test_a (__main__.T.test_a)\nFirst. ... ok\ntest_z (__main__.T.test_z) ... ok\n\n"+b"-"*70+b"\nRan 2 tests in 0.401s\n\nOK\n"
B = b"test_check (__main__.After.test_check) ... ok\n\n"+b"-"*70+b"\nRan 1 test in 0.001s\n\nOK\n"
SOURCE = dict(commit="d"*40,tree="a"*40)


class Tests(unittest.TestCase):
    def test_inventory(self):
        """Review a new suite without importing it."""
        self.assertEqual(t.members(ALPHA,RAW),TESTS[ALPHA]["methods"])
        self.assertEqual(t.members(BETA,SINGLE),TESTS[BETA]["methods"])
        got = t.catalog(TESTS,[BETA,t.BASE+"test_baseline.py",ALPHA],{ALPHA:RAW,BETA:SINGLE}.__getitem__,
                        {ALPHA:2},{"role":("alpha","T.test_z")})
        self.assertEqual(got,TESTS)
        self.assertEqual(list(got),[ALPHA,BETA])
        self.assertEqual(len(t.REFERENCES),6)

    def test_coverage(self):
        for listed,minimum,links in [
            ([ALPHA],{ALPHA:1},{}),([BETA],{ALPHA:1},{}),([ALPHA,BETA],{ALPHA:3},{}),
            ([ALPHA,BETA],{ALPHA:2},{"role":("alpha","T.test_missing")}),
            ([ALPHA,BETA,t.BASE+"test_unknown.py"],{},{}),
        ]:
            with self.assertRaises(ValueError):
                t.catalog(TESTS,listed,{ALPHA:RAW,BETA:SINGLE}.__getitem__,minimum,links)
        with self.assertRaises(ValueError):
            t.catalog(TESTS,TESTS,{ALPHA:RAW+b" ",BETA:SINGLE}.__getitem__,{},{})

    def test_static_limits(self):
        mocked = RAW.replace(b"    def test_z", b"    @patch.object(t,'run')\n    def test_z")
        self.assertEqual(t.members(ALPHA, b"from unittest.mock import patch\n"+mocked), TESTS[ALPHA]["methods"])
        with self.assertRaises(ValueError):
            t.members(ALPHA,mocked)
        for old,new in [(b"test_a",b"test_z"),(b"T(unittest.TestCase)",b"T(Other)"),
                        (b"    def test_z",b"    @unittest.skip('x')\n    def test_z"),
                        (b"unittest.main()",b"unittest.main(argv=[])"),
                        (b"if __name__",b"def load_tests(*args): pass\nif __name__")]:
            with self.assertRaises(ValueError):
                t.members(ALPHA,RAW.replace(old,new))

    def test_verbose_reader(self):
        self.assertEqual(t.report(A,TESTS[ALPHA]["methods"]),["T.test_a","T.test_z"])
        self.assertEqual(t.report(B,TESTS[BETA]["methods"]),["After.test_check"])
        for old,new in [(b"ok\n\n-",b"ok\n-"), (b"ok\n\n-",b"ok\n\n\n-"),
                        (b"First.",b"Other."),(b" ... ok",b" ... skipped"),
                        (b"T.test_z",b"T.test_a"),(b"2 tests",b"1 test"),
                        (b"OK",b"OK (skipped=1)"),(b"0.401s",b"nan"),
                        (b" ... ok",b" ... expected failure"), (b"ok",b"ok\nextra")]:
            with self.assertRaises(ValueError):
                t.report(A.replace(old,new),TESTS[ALPHA]["methods"])

    def prepare(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root=Path(tmp.name).resolve()
        self.folder=self.root/t.OWNER
        self.folder.mkdir()
        self.steps=t.recipe(self.root,TESTS,"/test/python",{})
        self.job=dict(t.bind(SOURCE),argv=self.steps[0]["argv"],env=self.steps[0]["env"],output=t.OWNER)
        self.manifest=dict(suites=TESTS,python=t.key("python"))
        self.pin=t.key("review")
        self.header=t.header(SOURCE,self.job,self.pin,self.manifest)
        self.rows=[]
        for i, (stage, data) in enumerate(zip(self.steps,[A,B],strict=True)):
            for label in ("tmp","regressions"):
                (self.folder/f"{label}-{i:03}").mkdir()
            (self.folder/stage["stdout"]).write_bytes(b"")
            (self.folder/stage["stderr"]).write_bytes(data)
            self.rows.append(dict(**stage,exit=0,startNs=1+2*i,endNs=2+2*i,userUs=1,systemUs=2,peakKiB=1,
                                  stdoutSha256=t.c.digest(b""),stderrSha256=t.c.digest(data)))

    def stamp(self,rows,**kwargs):
        raw=t.c.encode(dict(dict(self.header,**kwargs),events=rows))+b"\n"
        (self.folder/"receipt.json").write_bytes(raw)
        return dict(command=t.key(self.job),startNs=1,endNs=6,exit=0,sha256=t.c.digest(raw))

    def read(self,rows,**kwargs):
        return t.archive(self.folder,self.header,self.steps,TESTS,self.stamp(rows,**kwargs))

    def test_end_to_end(self):
        self.prepare()
        reservation=t.bind(SOURCE)
        self.assertEqual(reservation["policy"],t.key([dict(lane="serial",policy=t.key(SOURCE["commit"]),revision=SOURCE["commit"])]))
        with patch.object(t,"prepared",return_value=(self.job,self.steps,TESTS,self.manifest["python"])):
            self.assertEqual(t.jobs(self.root,SOURCE,{t.OWNER:reservation}),[self.job])
            self.assertEqual(t.dispatch(self.root,SOURCE,self.job),(self.steps,self.manifest))
            result=t.check(self.root,SOURCE,self.job,self.pin,self.stamp(self.rows))
            self.assertEqual((result["suiteCount"],result["methodCount"],result["costs"]["otherNs"]),(2,3,3))
            self.assertFalse(result["acceptance"])
            with self.assertRaises(ValueError):
                t.dispatch(self.root,SOURCE,dict(self.job,argv=["other"]))

    def test_resealed_streams(self):
        self.prepare()
        for mutate in (lambda rows:rows.reverse(),lambda rows:rows.pop(),
                       lambda rows:rows[0].update(suite=BETA),lambda rows:rows[0].update(exit=1),
                       lambda rows:rows[0].update(argv=["other"]),
                       lambda rows:rows[1].update(startNs=1),lambda rows:rows[1].update(endNs=7),
                       lambda rows:rows[0].update(userUs=True),lambda rows:rows[0].update(stderrSha256=t.c.digest(B))):
            changed=deepcopy(self.rows)
            mutate(changed)
            with self.assertRaises(ValueError):
                self.read(changed)
        self.rows[0]["stderrSha256"]=t.c.digest(B)
        (self.folder/self.rows[0]["stderr"]).write_bytes(B)
        with self.assertRaises(ValueError):
            self.read(self.rows)

    def test_identity(self):
        self.prepare()
        for change in ("review","inventory","python","revision","tree","command"):
            with self.assertRaises(ValueError):
                self.read(self.rows,**{change:t.key("other")})
        with self.assertRaises(ValueError):
            t.archive(self.folder,self.header,self.steps,TESTS,dict(self.stamp(self.rows),exit=1))

    def test_files(self):
        self.prepare()
        (self.folder/"extra").write_bytes(b"")
        with self.assertRaises(ValueError):
            self.read(self.rows)
        (self.folder/"extra").unlink()
        path=self.folder/"001.stdout"
        path.unlink()
        path.symlink_to("000.stdout")
        with self.assertRaises(ValueError):
            self.read(self.rows)


if __name__=="__main__":
    unittest.main()

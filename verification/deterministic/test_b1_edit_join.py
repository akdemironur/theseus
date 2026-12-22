"""In-memory public dependency doubles. All bytes, roles, tools and outputs are synthetic."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch
from time import monotonic_ns

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import test_b1_edit_baseline as fake


def replace(text, old, new):
    if text.count(old)!=1:
        raise ValueError("fixture substitution")
    return text.replace(old,new)


def fake_audits(folder, mode):
    mods=["CheckCount","CheckReset","GetterLinks" if mode=="direct" else "GetterAudit"]
    if mode=="subproof":
        mods.append("RankAudit")
    files={m+".lean":("reviewed audit " + m).encode() for m in mods}
    if mode!="direct":
        for side in "AB":
            name="getter"+side+".dag.json"
            files[name]=(folder/name).read_bytes()
    return files


def checked_audit(mod, log):
    if log!="reviewed " + mod + "\n":
        raise ValueError("failed audit " + mod)


def files():
    return {
        "receipts/ReceiptControls.lean":"""import ReceiptCount
import ReceiptReset
theorem foreign (test)
theorem missing (first)
theorem unknown (second)
theorem trailing (third)
theorem swapped (fourth)
theorem staleBindings (later)
""",
        "Binding.lean":"before\ndef exampleSite : a\n/-- The nonempty owner\nold proof\n",
        "TransportWitness.lean":"def payload : Block\ndef data (n : Nat)\n",
        "edits/ReuseChecks.lean":"""noncomputable section
def exampleArgs
theorem run (
should not appear
theorem newWinner (
#print axioms run
#print axioms newWinner
theorem issued
theorem both :
should not appear
theorem deletedBody (
#print axioms issued
""",
        "edits/SiblingAudit.lean":"import ReuseChecks\n[``Count.Replay.run,``OwnerReset.Replay.both,more]\n",
        "edits/SiblingCount.lean":"import ReuseCount\nsibling a\n",
        "edits/SiblingReset.lean":"import ReuseReset\nsibling b\n",
    }


class Join(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        mock=fake.Producer()
        cls.addClassCleanup(mock.doCleanups)
        mock.setUp()  # defines doubles and installs a guard against all subprocess creation
        cls.m=mock
        import b1_edit_join as j
        cls.j=j
        mock.bound.audits=fake_audits
        mock.bound.once=replace
        mock.bound.reader.audit=checked_audit
        for name in j.sources():
            file=mock.src/name
            if not file.exists():
                fake.emit(file,files().get(name.removeprefix("tests/framework/"),"invented " + name))
                mock.roster["files"][name]={"sha256":fake.digest(file)}
        native=mock.arm_job
        def arm_job(logs,tag,folder,args,**env):
            result=native(logs,tag,folder,args,**env)
            if tag=="EditInputs":
                (folder/j.LIB/(tag+".olean")).write_text("original EditInputs")
            if tag in mock.names:
                (folder/j.LIB/(tag+".olean")).write_text(tag+fake.digest(folder/(tag+".lean")))
            return result
        mock.arm_job=arm_job
        cls.groups={}
        wave=0
        for row,i in [("reuse",1),("edit",2)]:
            roles,obs=[],[]
            arms=j.arm.ARMS[row]
            for case in j.arm.CASES:
                first=None
                for kind in (arms if i%2 else arms[::-1]):
                    wave+=1
                    mock.setup_slot(kind,trial=i,case=case)
                    mock.owner.update(wave=wave,review="test")
                    mock.execute()
                    observed=mock.read(first)
                    first=observed["baseline"]
                    roles.append(mock.owner)
                    obs.append(observed)
            cls.groups[row]=(roles,obs)

    def setUp(self):
        self.jobs=[]
        self.fault=""
        self.joins=self.m.root/self._testMethodName
        self.joins.mkdir()
        self.m.base.job=self.job
        self.prepare()

    def prepare(self,row="reuse"):
        self.roles,self.obs=deepcopy(self.groups[row])
        self.spec=self.j.bind(self.m.runroot,self.joins,self.m.roster,self.roles)
        self.folder=Path(self.spec["folder"])
        self.args=(self.m.runroot,self.joins,self.m.roster,self.roles,self.obs,self.j.key(self.spec))

    def job(self,logs,tag,cwd,args,**extra):
        self.jobs.append((tag,cwd,args,extra))
        now=monotonic_ns()
        cmd=dict(args=args,cwd=str(cwd),env=self.m.arm.environment()|extra,timeout=240,watch="mock")
        fake.emit(logs/(tag+".cmd"),fake.encode(cmd))
        out=self.tools(tag,cwd,args,extra)
        fake.emit(logs/(tag+".stdout"),out)
        fake.emit(logs/(tag+".stderr"),"")
        stop=monotonic_ns()
        usage=dict(startNs=now,endNs=stop,outcome="passed")
        fake.emit(logs/(tag+".status"),fake.encode(dict(cmd,code=0,elapsedNs=stop-now,
              stdout=fake.digest(logs/(tag+".stdout")),stderr=fake.digest(logs/(tag+".stderr")),usage=usage)))
        return out,""

    def tools(self,tag,cwd,args,extra):
        self.assertEqual(extra.keys(),{"LEAN_PATH"})
        for p in extra["LEAN_PATH"].split(":"):
            self.assertTrue(Path(p).is_relative_to(self.folder))
            self.assertFalse(Path(p).is_relative_to(self.m.runroot))
        if args[0]=="leanchecker":
            mods=args[2:]
            if self.fault=="replay":
                mods=mods[:-1]
            return "".join("replaying "+m+"\n" for m in mods)
        if "--run" in args:
            self.assertEqual(args[-4].split("/")[-1],args[-3].split("/")[-1])
            self.assertNotEqual(args[-4],args[-3])
            return "swapped\n" if self.fault=="goals" else "\n".join(args[-2:])+"\n"
        obj=Path(args[args.index("-o")+1])
        mod=str(obj.relative_to(cwd)).replace("/",".").removesuffix(".olean")
        fake.emit(obj,"synthetic-"+mod)
        if mod in self.j.HEADLESS:
            return ""
        if mod not in self.j.REPORTS:
            return "reviewed "+mod+"\n" if mod!=self.fault else "incomplete"
        out=""
        if mod in ("SiblingCount","SiblingReset"):
            task=mod.removeprefix("Sibling").lower()
            out=task+".dag.json accepted trial a, deferred unresolved, sibling fixed b, rejected a, reopened b, unrelated goal preserved\n"
            if self.fault=="sibling":
                out=out.replace("reopened b","reopened a")
        for n in self.j.REPORTS[mod]:
            out+=f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        if mod=="SiblingAudit":
            for c in ["Count","Reset"]:
                out+=f"Sibling.{c}Edit.parent contains {c.lower()}.dag.json applied to the second binder\n"
        if mod=="ReceiptCoverage" and self.fault=="missingReport":
            out=out.split("\n",1)[1]
        if self.fault=="assumptions":
            out=out.replace("propext","unreviewed")
        return out

    def test_wrong_environment_before_writing(self):
        with patch.dict("os.environ", {"PATH": "/different"}):
            with self.assertRaisesRegex(ValueError, "join environment"):
                self.j.process(*self.args, writing=True)
        self.assertFalse(self.folder.exists())

    def run_join(self):
        with patch.dict("os.environ", self.j.arm.environment()):
            report=self.j.process(*self.args,writing=True)
        self.pin=fake.digest(self.folder/"report.json")
        return report

    def check_join(self):
        before=len(self.jobs)
        report=self.j.verify(*self.args,self.pin)
        self.assertEqual(before,len(self.jobs))
        return report

    def test_matched_reuse(self):
        result=self.run_join()
        self.assertEqual(self.check_join(),result)
        self.assertEqual(len(result["stages"]),27)
        self.assertFalse(result["acceptance"])
        self.assertEqual(len(result["arms"]),4)
        for kind in ["declaration-only","subproof"]:
            root=self.folder/"proofs"/kind
            for case in ("Count","Reset"):
                source=(root/("Measured"+case+".olean")).read_text()
                self.assertTrue(source.startswith("Measured"+case))
            self.assertEqual((root/"RankAudit.olean").exists(),kind=="subproof")
        self.assertFalse(any((self.folder/"common").glob("MeasuredCount.*")))
        self.assertNotIn("should not appear",(self.folder/"common/JoinInputs.lean").read_text())
        self.assertIn("import RankCount",(self.folder/"controls/SiblingCount.lean").read_text())
        self.assertIn("import RankReset",(self.folder/"controls/SiblingReset.lean").read_text())
        self.assertFalse((self.folder/"controls/MeasuredReset.olean").exists())

    def test_even_clean_reference(self):
        self.prepare("edit")
        result=self.run_join()
        self.assertEqual(self.check_join(),result)
        goals=[a for _,_,a,_ in self.jobs if "--run" in a]
        self.assertEqual(len(goals),4)
        self.assertTrue(all(Path(a[-4]).parent.name=="clean" for a in goals))
        self.assertEqual(len(result["stages"]),34)
        self.assertTrue((self.folder/"proofs/warm-lake/GetterLinks.olean").exists())

    def test_crossed_arms(self):
        self.obs.reverse()
        with self.assertRaisesRegex(ValueError,"unverified arm role"):
            self.run_join()
        self.assertFalse(self.jobs)

    def test_stale_role(self):
        self.roles[-1]["case"]="edit-a"
        with self.assertRaisesRegex(ValueError,"different edit pair"):
            self.run_join()
        self.assertFalse(self.jobs)

    def test_crossed_package(self):
        self.obs[2]["after"]=self.obs[0]["after"]
        with self.assertRaisesRegex(ValueError,"package changed"):
            self.run_join()
        self.assertFalse(self.jobs)

    def test_wrong_baseline(self):
        self.obs[2]["baseline"]=self.obs[0]["baseline"]
        with self.assertRaisesRegex(ValueError,"shared baseline"):
            self.run_join()

    def test_shadowed_input(self):
        self.run_join()
        dst=self.folder/"common/MeasuredReset.olean"
        fake.emit(dst,b"stale")
        with self.assertRaisesRegex(ValueError,"auxiliary inventory"):
            self.check_join()

    def test_swapped_objects(self):
        self.run_join()
        root=self.folder/"proofs/subproof"
        (root/"MeasuredCount.olean").write_bytes((root/"MeasuredReset.olean").read_bytes())
        with self.assertRaisesRegex(ValueError,"changed MeasuredCount"):
            self.check_join()

    def test_wrong_proofdata(self):
        self.run_join()
        root=self.folder/"proofs/subproof"
        (root/"count.dag.json").write_bytes((root/"reset.dag.json").read_bytes())
        with self.assertRaisesRegex(ValueError,"changed count"):
            self.check_join()

    def test_join_digest(self):
        self.run_join()
        self.pin="0"*64
        with self.assertRaisesRegex(ValueError,"supervisor join pin"):
            self.check_join()

    def test_missing_coverage(self):
        def omit(folder,mode):
            return {k:v for k,v in fake_audits(folder,mode).items() if k!="CheckReset.lean"}
        with patch.object(self.m.bound,"audits",omit), self.assertRaisesRegex(ValueError,"audit coverage"):
            self.run_join()

    def test_coverage_control(self):
        report=self.run_join()
        self.assertEqual(report,self.check_join())
        root=self.folder/"controls"
        source=(root/"ReceiptCoverage.lean").read_text()
        self.assertEqual(source.splitlines()[:6],["import RankCount","import RankReset",
            "import ReceiptProfiles","import tests.framework.KernelDeps","namespace ReceiptCases",
            "open Theseus.Framework.Revalidate"])
        for forbidden in ["ReceiptCount","ReceiptReset","MeasuredCount","MeasuredReset","foreign","staleBindings"]:
            self.assertNotIn(forbidden,source)
        names=["missing","unknown","trailing","swapped"]
        self.assertEqual([l.split()[2] for l in source.splitlines() if l.startswith("#print axioms")],names)
        self.assertIn("Plan.Loaded.reject",source)
        self.assertIn("tests/framework/receipts/ReceiptControls.lean",self.spec["files"])
        replay,=[args for tag,_,args,_ in self.jobs if tag=="controls-replay"]
        self.assertEqual(replay.count("ReceiptCoverage"),1)

    def test_wrong_coverage_cut(self):
        src=files()["receipts/ReceiptControls.lean"].replace("theorem missing (","theorem unexpected (")
        with patch.object(self.j,"public",return_value=src), self.assertRaisesRegex(ValueError,"public cut"):
            self.j.coverage_source()
        src=files()["receipts/ReceiptControls.lean"].replace("theorem unknown (","theorem other (")
        with patch.object(self.j,"public",return_value=src), self.assertRaisesRegex(ValueError,"receipt cut"):
            self.j.coverage_source()

    def test_missing_report(self):
        self.fault="missingReport"
        with self.assertRaisesRegex(ValueError,"ReceiptCases.missing"):
            self.run_join()

    def test_omitted_replay(self):
        self.fault="replay"
        with self.assertRaisesRegex(ValueError,"partial replay"):
            self.run_join()

    def test_judgment(self):
        self.fault="goals"
        with self.assertRaisesRegex(ValueError,"changed public judgment"):
            self.run_join()

    def test_wrong_sibling(self):
        self.fault="sibling"
        with self.assertRaisesRegex(ValueError,"sibling state"):
            self.run_join()

    def test_bad_rank_report(self):
        self.fault="RankAudit"
        with self.assertRaisesRegex(ValueError,"failed audit RankAudit"):
            self.run_join()

    def test_authority(self):
        self.args=(*self.args[:-1],"0"*64)
        with self.assertRaisesRegex(ValueError,"unreviewed comparison"):
            self.run_join()
        self.assertFalse(self.jobs)

    def test_accounting(self):
        report=self.run_join()
        self.assertEqual(report,self.check_join())
        with (patch.object(self.j.arm,"ARMS",{"reuse":self.j.arm.ARMS["reuse"]}),
              patch.object(self.j.arm,"TRIALS",[1]),patch.object(self.j.arm,"PASSES",["fresh"]),
              patch.object(self.j.base,"reduce_series",return_value={"acceptance":False})):
            result=self.j.account(self.roles,self.obs,[report])
            self.assertEqual(result["semantic"],[report])
            self.assertFalse(result["acceptance"])
            early=dict(report,clock={"startNs":1,"endNs":2})
            with self.assertRaisesRegex(ValueError,"overlap"):
                self.j.account(self.roles,self.obs,[early])
            crossed=deepcopy(report)
            crossed["arms"][0]["receipt"]=crossed["arms"][1]["receipt"]
            with self.assertRaisesRegex(ValueError,"other observations"):
                self.j.account(self.roles,self.obs,[crossed])
            with self.assertRaises(ValueError):
                self.j.account(self.roles,self.obs,[])

    def test_unreviewed_assumption(self):
        self.fault="assumptions"
        with self.assertRaisesRegex(ValueError,"unexpected assumption"):
            self.run_join()


if __name__=="__main__":
    unittest.main()

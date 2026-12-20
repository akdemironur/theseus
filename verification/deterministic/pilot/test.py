"""Small negative controls. Synthetic successes cannot establish process overlap."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run
import observe
from test_schedule import sample
from test_framework_replay_parts import Parts  # also exercise the original merge mutations


class Windows(unittest.TestCase):
    def setUp(self):
        self.a = dict(worker=11, pid=21, job="a", identity="1", output="x", batch="batch",
                      start_ns=1, exec_ns=30, alive_ns=70, end_ns=1000)
        self.b = dict(worker=12, pid=22, job="b", identity="2", output="y", batch="batch",
                      start_ns=2, exec_ns=60, alive_ns=80, end_ns=2000)

    def test_nested_bounds(self):
        self.assertEqual(observe.overlap([self.a,self.b])["overlap_ns"],10)
        for change in (dict(exec_ns=70),dict(exec_ns=79),dict(batch="retry")):
            self.assertIsNone(observe.overlap([self.a,dict(self.b,**change)]))

    def test_independent_jobs(self):
        for k in ("worker","pid","job","identity","output"):
            self.assertRaisesRegex(ValueError, "shared job", observe.overlap, [self.a,dict(self.b,**{k:self.a[k]})])

    def test_receipt(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            out = folder / "result"
            out.mkdir()
            (folder / "request.json").write_text("{}")
            (out / "inventory").write_text(f"Client\t{out}/tmp1/Client.olean\t3\tInit\n")
            child = dict(worker=11, group=11, threads="1", exit=0, peak_kib=7, cpu_s=.01,
                         path=str(out / "tmp1") + ":foo", polls=2)
            rows = []
            stages = []
            for index,cmd in enumerate((["lean", "--run", "inventory.lean", "Client"],
                                        ["leanchecker", "-v", "Client"])):
                log = ("inventory","kernel")[index]
                start = (index+1)*10
                rows.append(dict(child,pid=12+index,cmd=cmd,exe="/prefix/bin/"+cmd[0],log=str(out/log),
                                 start_ns=start,exec_ns=start+1,alive_ns=start+5,end_ns=start+8))
                stages.append(dict(command=cmd,log=log,peak_kib=7,wall_s=.1))
            worker = dict(metrics=dict(key="abc",wall_s=1,pid=11,cpu_s=.05),batch="b",started_ns=1)

            def inspect(data):
                (folder/"children.json").write_text(json.dumps(data))
                return observe.checked(folder,dict(stages=stages,family="reference"),"foo",Path("/prefix"),worker)
            self.assertEqual(inspect(rows)["pid"],13)
            for change in (dict(exec_ns=2),dict(alive_ns=None),dict(worker=8),dict(exit=1),
                           dict(path="other"),dict(exe="/bin/elan"),dict(cmd=["true"]),dict(threads="2"),
                           dict(pid=12),dict(group=13),dict(start_ns=11),dict(log="other"),dict(end_ns=10**10)):
                self.assertRaises(ValueError,inspect,[rows[0],dict(rows[1],**change)])

    def test_resource_stop(self):
        b = dict(monotonic_ns=123, memory=sample(), free=8*2**30,
                 io=dict(some=dict(avg10=0),full=dict(avg10=0)))
        e = dict(deepcopy(b),monotonic_ns=500)
        stats = dict(reports=1, max_running=2, throttled=0, attempts={"ok":run.COUNT})
        self.assertIsNone(run.stopping(b,e,stats,1,2))
        self.assertEqual(run.stopping(b,e,stats,2,1),"throughput declined")
        self.assertEqual(run.stopping(b,e,dict(stats,reports=2),1,2),"interrupted or retried trial")
        self.assertEqual(run.stopping(b,e,dict(stats,throttled=1),1,2),"resource pressure")
        self.assertEqual(run.stopping(b,dict(e,free=100),stats,1,2),"resource pressure")
        e["io"]["full"]["avg10"]=5
        self.assertEqual(run.stopping(b,e,stats,1,2),"resource pressure")
        e["io"]["full"]["avg10"]=0
        e["memory"]["swap_out"]+=2000
        self.assertEqual(run.stopping(b,e,stats,1,2),"memory or swap pressure")


if __name__ == "__main__":
    unittest.main()

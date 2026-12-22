"""Project trusted, serial, inclusive scope samples onto the adjacent exclusive ledger."""
from b1_icontrol import c, a, apps, key, same, need
from b1_isupport import STAGE

SCHEMA = "theseus.invalidation-resource-scopes/1"


def phase(name):
    if name.startswith(("write-","read-")):
        return "native"
    if name == "imports" or name.startswith("closure"):
        return "audit"
    if name == "kernel":
        return "replay"
    return "elaboration"


def subtract(a,b):
    need(type(a) is list and type(b) is list and len(a)==len(b)==3 and
         all(type(i) is int and i>=0 for i in a+b),"time, CPU, heartbeats required")
    diff = [x-y for x,y in zip(a,b)]
    need(min(diff)>=0 and (diff[0]>0 or max(diff)==0),"crossed intervals or reset counters")
    return diff


def project_scope(owner,stamp,records,batch,trusted,used):
    """All counts are measured at both ends of every scope in one owner's monotone coordinates.

    Child intervals belong only to the child. Adjacent equal cuts must agree in all dimensions.
    The top-level command trees must include every actual step in original order.
    """
    same(key(batch),c.pin(trusted),"resource stream")
    same(sorted(batch),["counters","owner","schema","scope","stamp"],"measurement fields")
    same([batch["schema"],batch["owner"],batch["stamp"]],[SCHEMA,owner,stamp["sha256"]],"measured owner")
    root = batch["scope"]
    same([root["stage"],root["begin"][0],root["end"][0]],["setup",stamp["startNs"],stamp["endNs"]],
         "meter envelope")
    leaves,seen,commands = [],set(),[]
    def walk(node,depth):
        same(sorted(node),sorted("stage begin end step raw exit children".split()),"scope fields")
        digest = c.pin(node["raw"])
        need(digest not in used and digest not in seen,"duplicate scope charge")
        seen.add(digest)
        start,end,stage = node["begin"],node["end"],node["stage"]
        need(stage in a.STAGES and type(node["children"]) is list and node["exit"]==0 and
             type(node["exit"]) is int and subtract(end,start)[0]>0,"unsuccessful or empty scope")
        cmd = node["step"]
        if cmd is not None:
            need(depth==1,"a command is an immediate child of its owner")
            commands.append([c.pin(cmd),stage,start[0],end[0]])
        def emit(begin,finish):
            elapsed,cpu,hb = subtract(finish,begin)
            if elapsed:
                raw = key([owner,stamp["sha256"],digest,stage,begin,finish,0])
                leaves.append(dict(stage=stage,startNs=begin[0],endNs=finish[0],
                                   cpuNs=cpu,hb=hb,exit=0,raw=raw))
        cursor = start
        for child in node["children"]:
            emit(cursor,child["begin"])
            walk(child,depth+1)
            cursor = child["end"]
        emit(cursor,end)

    walk(root,0)
    expected = []
    for rec in records:
        name = rec["step"]["name"]
        if owner!=STAGE:
            _,name = name.split("-",1)
        expected.append([key(rec),phase(name),rec["startNs"],rec["endNs"]])
    same(commands,expected,"resource ownership and command cuts")
    measured = subtract(root["end"],root["begin"])
    same([sum(e["endNs"]-e["startNs"] for e in leaves),
          sum(e["cpuNs"] for e in leaves),sum(e["hb"] for e in leaves)],measured,"conservation")
    counts = batch["counters"]
    if owner==STAGE:
        same(counts,{},"preparation has no algorithm counts")
    else:
        same(sorted(counts),sorted(a.COUNTERS),"adjacent counters")
        need(all(type(v) is int and v>=0 for v in counts.values()) and counts["failures"]==0,
             "missing counter or failed observation")
        need(set(c.CHARGE)<={e["stage"] for e in leaves},"missing matrix charge")
    used.update(seen)
    return leaves,measured


def pack(plan,prepared,setup_stamp,stamps,batches,expected):
    """Use only after check() on the support and together with b1_icontrol.check.

    expected contains independently protected hashes in the same order, including setup first.
    The joint reader requires batches and their protected hashes together.
    """
    same([prepared["preparation"],prepared["finishedNs"],prepared["sdk"]["elapsedNs"]],
         [setup_stamp["sha256"],setup_stamp["endNs"],setup_stamp["endNs"]-setup_stamp["startNs"]],
         "setup cost")
    owners = [STAGE,*plan.jobs]
    last,used,accounting,totals = 0,set(),[],[0,0,0]
    for k,stamp,batch,pin in zip(owners,[setup_stamp,*stamps],batches,expected,strict=True):
        need(last<=stamp["startNs"]<stamp["endNs"] and type(stamp["exit"]) is int and stamp["exit"]==0,
             "overlap or failed record")
        folder = STAGE if k==STAGE else plan.jobs[k]["output"]
        raw = apps.direct(plan.root/folder/"receipt.json").read_bytes()
        same(c.digest(raw),c.pin(stamp["sha256"]),"owner receipt")
        events,measured = project_scope(k,stamp,apps.parse(raw)["steps"],batch,pin,used)
        totals = [a+b for a,b in zip(totals,measured)]
        if k==STAGE:
            setup = dict(stamp=stamp["sha256"],measured=measured,events=events)
        else:
            ledger = dict(key=k,program=plan.runs[k]["row"]["program"],events=events,counters=batch["counters"])
            accounting.append(dict(stamp=stamp["sha256"],ledger=ledger))
        last = stamp["endNs"]
    return accounting,dict(setup=setup,columns=["elapsedNs","cpuNs","rawHeartbeats"],
                           totalIncludingSetup=totals,acceptance=False)

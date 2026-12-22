"""Per-prefix balance equations through the two verified concurrent applications."""
import b1_traces as t

SRC="Theseus/Framework/ProtocolCounters.lean"
MANUAL=t.PROTOCOL+"Compare.lean"
PINS={SRC:"e5ba07c83f8cbc3d1ec1612a80bb5cd1bad14fc91c364e0064c9f8bfbb34c624",
      MANUAL:"6ed3b5e27e2b83eeb4fcc8969c6310de563cb7d35f0efcbbd58b3b1003b57f77"}
INPUT,LINK,PROBE,AUDIT="BalanceInput","BalancePath","BalanceReject","BalanceAudit"
NS="ProtocolCheck.Balance."
BEGIN="\nnamespace ProtocolCheck.Balance\nopen Theseus Library.Concurrent\n\n"
END="\nend ProtocolCheck.Balance\n"
APP="Theseus.Applications."


def cell(s):
    return s["case"]=="cell"


def manual(s):
    return s["arm"]=="explicit"


def params(s):
    if cell(s):
        return "Cell.config","(Cell.model 0)","Cell.program","Unit Int","(Applications.Protected.post 0)",2
    return "FIFO.parallel","(FIFO.model 1)","Library.Concurrent.program","FIFO.Op FIFO.Answer","(FIFO.Result 1)",4


def application(s):
    return "Applications."+("Protected" if cell(s) else "Bounded")+".verified"


def witness(s):
    return "Applications.Protected.Witness.reaches" if cell(s) else "FIFO.Witness.zero"


def provider(s):
    c,d,_,_,_,n=params(s)
    deps=[t.CONCURRENT+"Protocol",t.CONCURRENT+("CellEntry" if cell(s) else "FifoLink")]
    if manual(s):
        body=t.read(SRC,(58,71),(147,151))+"\n"+t.once(t.read(MANUAL,(10,45)),"theorem explicit","theorem derive")
    else:
        body=t.once(t.read(SRC,(10,158)),"theorem infer","theorem derive")
    body=body.replace("returns","«returns»")
    return t.imported(deps)+BEGIN+body+f"""
theorem selected {{workers events state}} (trace : Trace {c} {d} workers events state) :
    Equations {c} workers events ∧ count {c} = {n} :=
  ⟨derive trace, rfl⟩
"""+END


def link(s):
    c,d,p,types,q,n=params(s)
    dep=APP+("CellSafety" if cell(s) else "QueueParallel")
    return t.imported([INPUT,dep])+BEGIN+f"""def Account : Machine {types} → Prop
  | .boot _ | .setup _ => Equations {c} {c}.workers []
  | .running pool => ∃ x, Trace {c} {d} pool.workers pool.log x ∧
      Equations {c} pool.workers pool.log
  | .finish h _ _ => ∃ ws x, Trace {c} {d} ws h x ∧ Equations {c} ws h ∧
      ∀ t, (ws t).complete

def Goal := ∀ {{b : Machine {types}}}, Path {p} {c} (.boot (initial {p})) b →
  Safe {p} {c} {d} {q} b ∧ ¬Race.DataRace b.events ∧ count {c} = {n} ∧ Account b

theorem linked {{b : Machine {types}}} (path : Path {p} {c} (.boot (initial {p})) b) :
    Safe {p} {c} {d} {q} b ∧ ¬Race.DataRace b.events ∧ count {c} = {n} ∧ Account b := by
  have entry := selected (Trace.empty (c:={c}) (d:={d}))
  have safe := {application(s)}.adequacy path
  refine ⟨safe.1, safe.2, entry.2, ?_⟩
  cases b with
  | boot | setup => exact entry.1
  | running pool =>
    obtain ⟨x,tr,_⟩ := ({application(s)}.prefix path).1
    exact ⟨x,tr,(selected tr).1⟩
  | finish h es u =>
    obtain ⟨ws,x,tr,done⟩ := {application(s)}.joined path
    exact ⟨ws,x,tr,(selected tr).1,done⟩
"""+END


def controls(s):
    c,d,p,_,_,_=params(s)
    hist,answer="Applications.Overlap.firstPair false 1 2",2
    if not cell(s):
        hist,answer="FIFO.Witness.zeroLog",0
    dep=APP+"CellWitness" if cell(s) else t.CONCURRENT+"FifoWitness"
    return t.imported([LINK,dep])+BEGIN+f"""def history := {hist}

theorem reached : ∃ es ws x, Path {p} {c} (.boot (initial {p}))
    (.finish history es (.final (.normal {answer}))) ∧
    Trace {c} {d} ws history x ∧ Equations {c} ws history := by
  obtain ⟨es,path⟩ := {witness(s)}{" false" if cell(s) else ""}
  have data := (linked path).2.2.2
  change ∃ ws x, Trace {c} {d} ws history x ∧ Equations {c} ws history ∧
    ∀ t, (ws t).complete at data
  obtain ⟨ws,x,tr,eq,_⟩ := data
  exact ⟨es,ws,x,path,tr,eq⟩

theorem noWaitCredit :
    (history.take 2).countP isCall = 2 ∧ (history.take 2).countP isCommit = 0 ∧
    (history.take 2).countP isCommit ≠ (history.take 2).countP isCall := by decide +kernel

theorem singleCharge :
    (history.take 3).countP isCommit = 1 ∧ (history.take 4).countP isRet = 1 ∧
    (history.take 4).countP isCommit = 1 ∧
    (history.take 4).countP isCommit ≠ (history.take 3).countP isCommit + 1 := by decide +kernel

theorem zeroOffset :
    ({c}.workers false).seq = 0 ∧ ({c}.workers true).seq = 0 ∧
    ([] : List _).countP (@isRet {"Unit Int" if cell(s) else "FIFO.Op FIFO.Answer"}) ≠
      ({c}.workers false).seq + ({c}.workers true).seq + 1 := by decide +kernel
"""+END


def audit(s,target,roots,mods):
    mech=["base","request","publish","reply","inventory","Law.sound","generated","candidates"]
    forbidden="".join(", `"+NS+m for m in mech) if manual(s) else ""
    used=["remaining_call","remaining_wait","remaining_ret"]+([] if manual(s) else mech)
    return (t.imported([PROBE,"tests.framework.AuditParts"])+BEGIN+"open Lean Tests\n\n"+
            t.assumptions(roots)+t.compare_type(target,"Goal")+f"""set_option maxHeartbeats 30000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [`Lean.trustCompiler, `Lean.ofReduceBool, `Lean.ofReduceNat,
    `Theseus.Framework.Protocol.Counters, `ProtocolCheck.Compare{forbidden}]
  let witnessFree := [`Theseus.Applications.Protected.Witness, `Theseus.Library.Concurrent.FIFO.Witness]
  checkPass env [``linked] (blocked ++ witnessFree)
    [``selected, ``derive, ``{application(s)}, ``Verified.adequacy, ``Verified.prefix, ``Verified.joined]
  checkPass env [``derive] (blocked ++ witnessFree) {t.quoted(used)}
  checkParts env [`BalanceInput, `BalancePath] (blocked ++ witnessFree) [``linked]
  checkPass env [``reached] blocked [``linked, ``{witness(s)}, ``history]
  checkPass env {t.quoted(roots)} blocked []
"""+t.report(mods,s)+END)


class Counters(t.Review):
    ROW="counters"
    POLICY="1e741b49384fd7d2e6731a5563ff024d939aa5087fe4209b053e53323273b55e"
    INPUT_MODE="annotated"
    SELF=t.p.BASE+"b1_counters.py"
    SITES,ARMS=["cell","fifo"],["explicit","generated"]
    CHARGES=["counter-terms","induction","invariant-imports"]
    MEASURED,AUDIT,PINS,JOB=LINK,AUDIT,PINS,"bookkeeping"

    def target(self,s):
        return NS+"linked"

    def endpoints(self,s):
        return {"trace":[NS+"selected",NS+"reached"],
                "counters":[NS+"derive"]+([] if manual(s) else [NS+"inventory",NS+"Law.sound"]),
                "protocol":[self.target(s)]}

    def controls(self,s):
        return {"proof:credited-wait":[NS+"noWaitCredit"],
                "proof:duplicate-charge":[NS+"singleCharge"],
                "proof:wrong-initial-offset":[NS+"zeroOffset"]}

    def roots(self,s):
        return [n for roles in (self.endpoints(s),self.controls(s)) for group in roles.values() for n in group]

    def lean(self,s):
        texts={INPUT:provider(s),LINK:link(s),PROBE:controls(s)}
        texts[AUDIT]=audit(s,self.target(s),self.roots(s),list(texts))
        return texts

    def scope(self,s,case,active):
        t.need(not any(m.startswith(("Protocol","Theseus.Framework.Protocol")) for m in case["graph"]),
               "unprojected counter proof")
        t.need(not any(m.endswith(("CellWitness","FifoWitness")) for m in active["graph"]),
               "schedule provider visible to universal proof")
        t.need(t.CONCURRENT+"Protocol" in active["graph"],"missing concrete trace")

    def charges(self,s):
        return {"counter-terms":[INPUT],"induction":[INPUT,LINK],
                "invariant-imports":[t.CONCURRENT+"Protocol",t.CONCURRENT+"Adequacy",
                                     APP+("CellLink" if cell(s) else "QueueParallel")]}

    def evidence(self,s,texts):
        body=texts[INPUT]
        t.need("induction tr" in body and "theorem selected" in body,"trace induction required")
        for marker in ("def generated","theorem Law.sound","theorem inventory","rw [inventory.2] at all"):
            t.same(marker in body,not manual(s),"counter route "+marker)
        return dict(equations=4,enumerated=0 if manual(s) else 252,total=2 if cell(s) else 4,
                    positive="all paths",witness=witness(s),controlsAfterLink=True)


runner=Counters()
project,sources=runner.project,runner.sources
bind,approved=runner.bind,runner.approved
produce,check=runner.produce,runner.check

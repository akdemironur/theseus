"""Explicit and generated protected ledgers at the original scheduler and price."""

import b1_traces as t

PINS = {
    "tests/framework/protocol/ProtocolCompare.lean": "6ed3b5e27e2b83eeb4fcc8969c6310de563cb7d35f0efcbbd58b3b1003b57f77",
    "tests/framework/protocol/ProtocolLink.lean": "80ce6c7294d4790424ab721876df815e8af83f7aade796fe7a05b5cb8b30f94e",
    "tests/framework/protocol/ProtocolProtectedCompare.lean": "b06d484d9bb593c95ad21a4303fa194ef8c40b4d34651dcbbeb4e16e54253d8f",
    "tests/framework/protocol/ProtocolProtectedAudit.lean": "f0da0d7a197eaef6a9eca4703f878ce87e9b3d1c01929c5f2ec6e3308c18ebf2",
    "tests/framework/protocol/ProtocolControls.lean": "6be412a8fff12522358a94829ae5794d3e05613ce1f448cc34f32c6b62cebfad",
    "tests/framework/protocol/ProtocolExamples.lean": "952fc6fcd02ee6ceaaedd63f9bc014c90ff107f6e813f675c090d81406e7a726",
    "tests/framework/protocol/ProtocolWitness.lean": "6f799b21d9eeabc7b7eb703c0c290442d117a8261e4877913db6f08bd7718b69",
    "tests/framework/protocol/ProtocolEqualLink.lean": "b84f88bd6645c540c163227ec7fc04e7049c895ef7b116eabad0ace9b05a0be6",
    "tests/framework/protocol/ProtocolOpen.lean": "b4fe90f3570cb2c1215c2ec3f647035a2b8dcfed71a372d3a1885da437953a80",
    "Theseus/Framework/ProtocolCounters.lean": "e5ba07c83f8cbc3d1ec1612a80bb5cd1bad14fc91c364e0064c9f8bfbb34c624",
    "Theseus/Framework/ProtocolTotals.lean": "46786e06a4d57d0cde767dacab4ada7c4cad81f373a6ada2ad5954ab14053df4",
    "Theseus/Framework/ProtocolLoan.lean": "3dc7d9834dbd659246bc5d8e8baa2e813c0608f7075c74fa9d0e64ec1a3618d8",
    "Theseus/Framework/ProtocolStep.lean": "3233679c74576ae2a878795dabfdd77420eb1ae27ebed0afab12ecbd3e4e8d25",
    "Theseus/Framework/ProtocolSafety.lean": "03b04d30714b7fd3c61bd8fec1fe3b5dfb2c61ce58d0067fc213d9124af4189d",
}
PLAN,LEDGER,INPUT,PROBE,AUDIT="LoanProvider","LoanCounts","LoanInput","LoanReject","LoanAudit"
NS="ProtocolCheck.ProtectedCompare."
ACTIVE="ProtocolCheck.ProtectedAudit."
FW="Theseus.Framework.Protocol"


def cell(s):
    return s["case"]=="cell"


def direct(s):
    return s["arm"]=="explicit"


def provider(s):
    return "Scalar" if cell(s) else "QueueCheck"


def plan(s):
    # Keep the public plan proof without bringing either published Plan.all
    # application into the positive module. Retain the original witness imports downstream.
    text=t.read(t.PROTOCOL+"Link.lean",(1,1),(2,2) if cell(s) else (3,3),
                (7,9),(10,15) if cell(s) else (35,43))
    return t.once(text,"theorem plan","theorem trialPlan")+f"end {provider(s)}\nend ProtocolCheck\n"


def application(s):
    target=127+2*int(not cell(s))+int(not direct(s))
    code=t.imported([PLAN,"Theseus.Framework.ProtocolTotals"]+([LEDGER] if direct(s) else []))
    code+=t.read(t.PROTOCOL+"ProtectedCompare.lean",(16,43),(44,48) if direct(s) else (49,53),
                 (54,84),(85,110) if direct(s) else (111,118),(119,122) if cell(s) else (123,126),
                 (target,target),(144,145))
    return t.once(code,".plan rfl",".trialPlan rfl")


def source(*spans):
    return t.read(t.PROTOCOL+"ProtectedAudit.lean",*spans)


def controls(s):
    scalar="""
theorem pastCell :
    let h := Applications.Overlap.firstPair false 1 2
    let snapshot := Protocol.replay Cell.config (Cell.model 0) h
    (∃ es, Path Cell.program Cell.config (.boot (initial Cell.program))
      (.finish h es (.final (.normal 2)))) ∧
    snapshot.index false 0 = some (.saved () 0 1 0 true) ∧ snapshot.current ≠ 1 :=
  ⟨Applications.Protected.Witness.reaches false,rfl,by decide +kernel⟩
""" if cell(s) else ""
    return (t.imported([INPUT,"ProtocolControls","ProtocolEqualLink","tests.framework.AuditParts"])+
            source((6,41))+scalar+"\nend ProtocolCheck.ProtectedAudit\n")


def audit(s,entry,roots,mods):
    claim=s["case"].capitalize()+"Claim"
    name=entry.split(".")[-1]
    # Apply the existing checks for the open client, generic frame, actual WP,
    # race claim, lock discipline and selected resource model.
    setup=source((45,50))+source((51,54)).replace(provider(s)+".plan",provider(s)+".trialPlan")
    setup=setup.replace("20000000","30000000")
    setup+=source((55,66)).replace("``Scalar.plan, ``QueueCheck.plan",
                                   "``Scalar.plan, ``QueueCheck.plan, ``"+provider(s)+".trialPlan")
    setup+=source((68,69) if cell(s) else (70,72),(74,75) if direct(s) else (76,77))
    other="fifo" if cell(s) else "cell"
    chosen="[``explicit, ``explicitFrame, ``Protocol.Priced.implements, ``manualLedger, ``Compare.explicit]" if direct(s) else (
        "[``generated, ``generatedFrame, ``Protocol.Plan.all, ``Protocol.Sealed]")
    deny="derived ++ [`ProtocolCheck.ProtectedCompare.generated]" if direct(s) else (
        "old ++ [`ProtocolCheck.ProtectedCompare.explicit, `ProtocolCheck.Compare.explicit]")
    return (t.imported([PROBE])+source((6,7))+t.assumptions(roots)+t.compare_type(entry,claim)+setup+f"""
  checkPass env [``{name}]
    (schedules ++ {other} ++ [``Scalar.plan,``QueueCheck.plan] ++ {deny})
    ({s["case"]} ++ shared ++ {"old" if direct(s) else "derived"} ++ {chosen})
"""+source((87,95))+f"""
  checkParts env [`LoanProvider, `LoanInput] schedules [``{provider(s)}.trialPlan, ``{name}]
  checkPass env {t.quoted(roots)} [`Lean.trustCompiler, `Lean.ofReduceBool, `Lean.ofReduceNat] []
"""+t.report(mods,s)+"\nend ProtocolCheck.ProtectedAudit\n")


class Protected(t.Review):
    ROW="protected"
    POLICY="d690e47c494bb8a0099f69b7a23c9c8ab821e885ec84ad276f118bbd6457abed"
    SELF=t.p.BASE+"b1_protected.py"
    SITES,ARMS=["cell","fifo"],["explicit","generated"]
    CHARGES=["split-loan","frame","release-lemmas","history-relations"]
    MEASURED,AUDIT,PINS,JOB=INPUT,AUDIT,PINS,"bookkeeping"

    def target(self,s):
        return NS+s["arm"]+s["case"].capitalize()

    def endpoints(self,s):
        family="ProtocolCheck."+provider(s)+"."
        return {"indexed":[NS+s["arm"]+"Frame"],"protocol":[NS+s["arm"],NS+"paid"],
                "client":[family+"method",family+"client"],"link":[family+"trialPlan"],
                "safety":[self.target(s)],"race":[self.target(s),t.CONCURRENT+"Path.raceFree"],
                "witness":(["ProtocolCheck.Reached.holding","ProtocolCheck.Reached.scalar"] if cell(s) else
                           ["ProtocolCheck.Equal.twoPushes","ProtocolCheck.Reached.failedFirst",
                            "ProtocolCheck.Reached.reversedOnMachine"])}

    def controls(self,s):
        ctl="ProtocolCheck.Controls."
        return {"proof:publication-at-acquire":[ACTIVE+"noEarly","ProtocolCheck.Examples.noPublication"],
                "proof:lost-outer-frame":[NS+"keep",ctl+"preserveOuter"],
                "proof:wrong-lock-order":[ctl+"otherLocked"],
                "proof:historic-current-confusion":[ctl+"noOldPayload",ACTIVE+"atRelease",
                                                    ctl+"wrongOutput",ctl+"noReturnCharge"]+([ACTIVE+"pastCell"] if cell(s) else [])}

    def roots(self,s):
        roles=self.endpoints(s)
        return [self.target(s),*(n for k in ("indexed","protocol","client","link","witness") for n in roles[k]),
                *(k for group in self.controls(s).values() for k in group)]

    def lean(self,s):
        texts={PLAN:plan(s)}
        if direct(s):
            texts[LEDGER]=t.read(t.PROTOCOL+"Compare.lean",(1,46))+"end ProtocolCheck.Compare\n"
        texts[INPUT]=application(s)
        texts[PROBE]=controls(s)
        texts[AUDIT]=audit(s,self.target(s),self.roots(s),list(texts))
        return texts

    def scope(self,s,case,active):
        t.same({k for k in active["graph"] if k.startswith("Protocol")}=={"ProtocolOpen"},True,
               "unexpected protocol consumer in measured environment")
        t.same(LEDGER in active["graph"],direct(s),"induction scope")
        t.need(not any(m.endswith(("CellWitness","FifoWitness")) for m in active["graph"]),
               "witness before application")
        t.need({"ProtocolCompare","ProtocolProtectedCompare","ProtocolProtectedAudit"}.isdisjoint(case["graph"]),
               "unprojected induction or completed application")

    def charges(self,s):
        sync=t.CONCURRENT+"Lock" if direct(s) else FW+"Loan"
        return {"split-loan":[sync,t.CONCURRENT+"Invariant","ProtocolOpen"],
                "frame":[INPUT,t.CONCURRENT+"Preservation" if direct(s) else FW+"Step"],
                "release-lemmas":[sync,PROBE],
                "history-relations":[INPUT,FW+"Counters",FW+"Identity",FW+"Replay",FW+"Totals"]+
                                    ([LEDGER] if direct(s) else [FW+"Safety"])}

    def evidence(self,s,texts):
        t.need(".trialPlan rfl" in texts[INPUT] and "theorem trialPlan" in texts[PLAN],"selected plan missing")
        return dict(totalCharge=0 if cell(s) else 6, operationCosts=([0] if cell(s) else [2,1]),
                    inferredBalanceEquations=0 if direct(s) else 4, userBalanceEquations=4 if direct(s) else 0,
                    allPaths=True,arm=s["arm"],schedulerSample=False)


runner=Protected()
project,sources=runner.project,runner.sources
bind,approved=runner.bind,runner.approved
produce,check=runner.produce,runner.check

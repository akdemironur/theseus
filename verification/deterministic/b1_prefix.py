"""Open prefix checker and concrete path links at a pending cut."""

import b1_traces as t

PINS = {
    "tests/framework/protocol/ProtocolPrefixCompare.lean": "d351c6203f50c342c447fde2e616270009cb007fad1af5dd2c90df658fb17c91",
    "tests/framework/protocol/ProtocolPrefixAudit.lean": "3714055d5f589e86d1a6b2305e4cc853b783efa7023dff776dbf5fbd14065163",
    "tests/framework/protocol/ProtocolControls.lean": "6be412a8fff12522358a94829ae5794d3e05613ce1f448cc34f32c6b62cebfad",
    "tests/framework/protocol/ProtocolExamples.lean": "952fc6fcd02ee6ceaaedd63f9bc014c90ff107f6e813f675c090d81406e7a726",
    "tests/framework/protocol/ProtocolWitness.lean": "6f799b21d9eeabc7b7eb703c0c290442d117a8261e4877913db6f08bd7718b69",
    "tests/framework/protocol/ProtocolEqualLink.lean": "b84f88bd6645c540c163227ec7fc04e7049c895ef7b116eabad0ace9b05a0be6",
    "tests/framework/protocol/ProtocolOpen.lean": "b4fe90f3570cb2c1215c2ec3f647035a2b8dcfed71a372d3a1885da437953a80",
    "Theseus/Framework/ProtocolIdentity.lean": "ee1a975bc5e8bfc14160bc69ff4b4060f68249865483f7d47f6b08fb930a987a",
    "Theseus/Framework/ProtocolReplay.lean": "7e469954e8642fe34a0b0f943ad2d1e32d1f444fc5af5b45b20daa8c7dd0604a",
}
INPUT,LINK,AUDIT="PendingInput","PendingLink","PendingAudit"
NS="ProtocolCheck.Prefix."
REPLAY,IDENTITY="Theseus.Framework.ProtocolReplay","Theseus.Framework.ProtocolIdentity"


def raw(*spans):
    return t.read(t.PROTOCOL+"PrefixCompare.lean",*spans)


def review(*spans):
    return t.read(t.PROTOCOL+"PrefixAudit.lean",*spans)


def cell(s):
    return s["case"]=="cell"


def explicit(s):
    return s["arm"]=="explicit"


def selected(s):
    return s["arm"].capitalize()+"."+s["case"]


def linked(s):
    return s["case"]+s["arm"].capitalize()


def application(s):
    common=raw((1,53),(54,58) if cell(s) else (59,70))
    if explicit(s):
        proof=raw((71,105),(106,168) if cell(s) else (169,256),(257,258))
    else:
        proof=raw((259,273),(274,274) if cell(s) else (275,275),(276,278))
    return common+proof+raw((285,285))


def link(s):
    start=30+4*int(not cell(s))+2*int(not explicit(s))
    out=t.imported([INPUT,"ProtocolEqualLink","ProtocolControls"])+review((7,25),
        (26,27) if cell(s) else (28,28),(start,start+1))
    if cell(s):
        out+="""
theorem wrongSaved :
    (Protocol.replay Cell.config (Cell.model 0) cellHead).index false 0 ≠
      some (.saved () 0 1 1 false) := by
  intro wrong
  cases wrong
"""
    else:
        claim=review((44,51)).split(" := by")[0]
        out+=review((39,74))+f"\ntheorem checkedFailure :\n{claim} := failedAtCut {linked(s)}\n"
    return out+"""
/-- There can be no continuation between states with incompatible logs. -/
theorem noMachineSplice {p : Program} {c : Source O A} {a b : Machine O A}
    (bad : ¬ (a.log <+: b.log)) : ¬ Path p c a b :=
  fun run => bad (Paths.appendOnly run)

end ProtocolCheck.Prefix
"""


def audit(s,roots):
    base=review((125,131),(137,144))
    base=base.replace("14000000","30000000")
    if explicit(s):
        rule=review((132,132) if cell(s) else (133,133),(134,135))
        boundary="cellProof" if cell(s) else "fifoProof"
        final="publish" if cell(s) else "new"
        expected=f"(``Protocol.Grows.{final} :: manual ++ {boundary})"
        deny="againstExplicit"
    else:
        rule=review((136,136))
        expected="inferred"
        deny="againstInferred"
    if cell(s):
        chosen,other=("Applications.Protected.Witness.reaches", "FIFO.Witness.one")
        provider="Applications.Protected.verified"
        extra=""
    else:
        chosen,other=("FIFO.Witness.one","Applications.Protected.Witness.reaches")
        provider="Applications.Bounded.verified"
        extra=f"""
  checkPass env [``failedAtCut] (witnesses.take 4 ++ againstExplicit.take 1 ++ againstInferred)
    [``Report.preserved, ``Protocol.Grows.saved, ``Paths.queue]
  checkPass env [``checkedFailure] ({deny}.take 1)
    [``{linked(s)}, ``failedAtCut, ``Paths.queue]
"""
    body=review((7,8))+"open Lean Theseus.Tests\n"+t.assumptions(roots)
    return (t.imported([LINK,"tests.framework.AuditParts"])+body+
            t.compare_type(NS+linked(s),s["case"].capitalize()+"Goal")+base+rule+f"""
  checkPass env [``{selected(s)}] (openBlocks ++ {deny}) {expected}
  checkPass env [``{linked(s)}] (banned ++ {deny} ++ [``{other},``FIFO.Witness.zero,``FIFO.Witness.delayed])
    ([``link,``client,``Verified.adequacy,``{selected(s)},``{chosen},``{provider}] ++ {expected})
  checkParts env [`PendingInput] openBlocks [``client,``{selected(s)}]
  checkPass env [``noMachineSplice] [] [``Paths.appendOnly]
  checkPass env [``Examples.pendingResponses,``Examples.identities,``Examples.reverseReplies]
    [`Theseus.Library.Concurrent.FIFO.Witness] [``Protocol.prefixLaw]
  checkPass env [``Equal.twoPushes,``Reached.reversedOnMachine,``Equal.reusedKey]
    [`Theseus.Applications.Protected.Witness] [``FIFO.Witness.one,``FIFO.Witness.delayed,``Protocol.distinctReturns]
  checkPass env {t.quoted(roots)} [`Lean.trustCompiler, `Lean.ofReduceBool, `Lean.ofReduceNat] []
"""+extra+t.report([INPUT,LINK],s)+"\nend ProtocolCheck.Prefix\n")


class Prefix(t.Review):
    ROW="prefix"
    POLICY="059e20c4d0ad539034fc9bfd91db3438f7991abbf8350d96a3b09d31378f63ea"
    INPUT_MODE="annotated"
    SELF=t.p.BASE+"b1_prefix.py"
    SITES,ARMS=["cell","fifo"],["explicit","inferred"]
    CHARGES=["identity-map","cursor-laws","prefix-boundary"]
    MEASURED,AUDIT,PINS,JOB=INPUT,AUDIT,PINS,"bookkeeping"

    def target(self,s):
        return NS+linked(s)

    def endpoints(self,s):
        return {"trace":["Theseus.Library.Concurrent.Trace"],"prefix":[NS+selected(s)],
                "protocol":[NS+"Report",NS+"Check"],"client":[NS+"client"],"link":[self.target(s)],
                "witness":(["Theseus.Applications.Protected.Witness.reaches"] if cell(s) else
                           ["Theseus.Library.Concurrent.FIFO.Witness.one",NS+"checkedFailure"])}

    def controls(self,s):
        control="ProtocolCheck.Controls."
        return {"proof:duplicate-sequence":[control+"noDuplicate","ProtocolCheck.Equal.reusedKey"],
                "proof:wrong-output":[control+"wrongOutput",control+"wrongAnswer",
                                      NS+("wrongSaved" if cell(s) else "rejectWrongCell")],
                "proof:incompatible-prefix":[control+"wrongBoundary"],
                "proof:spliced-schedule":[control+"swappedValid",control+"noSplice",NS+"noMachineSplice"],
                **({} if cell(s) else {"proof:lost-failed-commit":[NS+"rejectLostCommit",control+"noLostFailure"]})}

    def roots(self,s):
        return [NS+selected(s),NS+"client",self.target(s),*self.endpoints(s)["witness"],
                "ProtocolCheck.Examples.reverseReplies","ProtocolCheck.Examples.pendingResponses",
                "ProtocolCheck.Examples.identities","ProtocolCheck.Equal.twoPushes",
                "ProtocolCheck.Reached.reversedOnMachine",*(k for group in self.controls(s).values() for k in group)]

    def lean(self,s):
        return {INPUT:application(s),LINK:link(s),AUDIT:audit(s,self.roots(s))}

    def scope(self,s,case,active):
        t.need(not any(m.startswith("Protocol") or m.endswith(("CellWitness","FifoWitness")) for m in active["graph"]),
               "prefix has an implementation, witness or previous comparison")
        t.need({"ProtocolPrefixCompare","ProtocolPrefixAudit","ProtocolProtectedCompare"}.isdisjoint(case["graph"]),
               "complete comparison imported")

    def charges(self,s):
        return {"identity-map":[REPLAY,INPUT],"cursor-laws":[IDENTITY,INPUT],"prefix-boundary":[INPUT,LINK]}

    def evidence(self,s,texts):
        cut=3 if cell(s) else 8
        total=6 if cell(s) else 12
        term=texts[INPUT]
        events=sum(term.count("."+k+" ") for k in ("call","commit","ret")) if not explicit(s) else None
        if explicit(s):
            t.same(term.count(".snoc ("),total,"manual event steps")
        else:
            t.same(events,total,"supplied fixed trace")
            t.need("exact .snoc ih next (records " in term,"missing identity induction")
        return dict(givenEvents=total,headEvents=cut,suffixEvents=total-cut,
                    inferredIdentitySteps=0 if explicit(s) else total,
                    manualIdentitySteps=total if explicit(s) else 0)


runner=Prefix()
project,sources=runner.project,runner.sources
bind,approved=runner.bind,runner.approved
produce,check=runner.produce,runner.check

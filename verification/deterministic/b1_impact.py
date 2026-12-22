"""Source counts on the fixed public denominator. No claims about completed runs."""
from statistics import mean, median

import b1_coverage as c
import b1_priceview as v
from b1_current_build import same, need

SELF = c.BASE+"b1_impact.py"
SCOPES = ("spans", "replacement")
ROLES = ("body","client")
LABELS = ("mechanical","authored")


def tokens(cost):
    return [cost.get(k,{}).get("tokens",0) for k in LABELS]


def compare(old, current):
    need(len(old)==len(current)==2 and all(type(a) is int and 0<=a<=b and type(b) is int
         for a,b in (old,current)), "invalid token costs")
    delta=[a-b for a,b in zip(old,current,strict=True)]
    return dict(before=old,after=current,saved=delta,
                reduction=[s/b if b else None for s,b in zip(delta,old,strict=True)])


def statistics(rows, i):
    values={k:v["reduction"][i] for k,v in rows.items() if v["before"][i]>0}
    return dict(minimum=min(values.values(),default=None),
                worst=sorted(k for k,v in values.items() if v==min(values.values())),
                median=median(values.values()) if values else None,mean=mean(values.values()) if values else None,
                regressions=sorted(k for k,v in values.items() if v<0),
                zeroBaselines=sorted(set(rows)-values.keys()))


def demand(panel, measures):
    """Use the intersection of strict improvements, including the all-handwritten sensitivity."""
    same(sorted(measures),sorted(SCOPES),"both price scopes")
    saved={role:set(panel["selection"]["material"][role]) for role in ROLES}
    totals=True
    views={}
    for scope in SCOPES:
        old=panel["tokens"][scope]
        report=measures[scope]
        a=report["panel"]
        total=compare(old["panel"],tokens(a["combined"]))
        totals &= min(total["saved"])>0
        families={}
        for role in ROLES:
            fixed=old["family"][role]
            same(sorted(a["family"][role]),sorted(fixed),"matched family set")
            rows={k:compare(before,tokens(a["family"][role][k])) for k,before in fixed.items()}
            saved[role].intersection_update(k for k,r in rows.items() if min(r["saved"])>0)
            families[role]=dict(rows=rows,statistics={k:statistics(rows,i) for i,k in enumerate(LABELS)})
        views[scope]=dict(panel=total,inventory=compare(old["inventory"],tokens(report["all"]["combined"])),
                          family=families)
    return dict(views=views,lowerPanelTotals=totals,robust={r:sorted(s) for r,s in saved.items()},
                sourceThreshold=totals and all(len(s)>=2 for s in saved.values()))


def evaluate(bills, full, panel, inventory):
    """Re-price each line union, including the subset. Reusing a sum over links would double charge."""
    m=v.meter({})
    chosen=set(panel["selection"]["tasks"])
    tasks=m.comparison(inventory)
    same(sorted(tasks),sorted({r[0] for r in panel["cases"]}),"task identities")
    same([len(chosen),len(tasks),len(panel["cases"])],[16,21,27],"frozen denominator")
    same(sorted(chosen),sorted(k for k,t in tasks.items() if t["family"] in panel["selection"]["features"]),
         "selected family membership")
    subset=dict(inventory,tasks=[tasks[k] for k in sorted(chosen)])
    tables={}
    for scope in SCOPES:
        bill=bills[scope]
        # Effort validates all source digests and requires exactly one category on intersecting lines.
        all_tasks=m.effort(inventory,v.ROOT,bill)
        same(all_tasks,full[scope]["after"],"mismatched effort summary")
        part=m.effort(subset,v.ROOT,dict(bill,costs={k:bill["costs"][k] for k in chosen}))
        tables[scope]=dict(all=all_tasks,panel=part)
    sig=demand(panel,tables)
    return dict(schema="theseus.b1-impact/1",scale=list(LABELS),cohort="known-comparison",
                revision=panel["revision"],coverage=dict(tasks=len(tasks),panel=len(chosen),targets=len(panel["cases"])),
                charges={n:c.key(bills[n]) for n in SCOPES},ledgers=tables,**sig,
                acceptance=False,promotion=False)


def verified(folder,review,src,authority):
    """Consume a live legacy-price reader verdict. Rebind charge files to its actual observations."""
    import b1_legacyprice as price
    same([authority[k] for k in ("schema","status","review","revision","tree","stage","exit","acceptance")],
         [price.SCHEMA,"checked-observations",review,src["commit"],src["tree"],"effort",0,False],
         "live source meter")
    same(v.digest(folder/"receipt.json"),authority["observation"],"meter observation")
    def stable():
        same(c.key(price.inventory(folder,"effort",price.recipe(folder.parent,"effort"))),
             authority["artifacts"],"meter files")
    stable()
    full=v.read(folder/"cost/effort.json")
    same(c.key(full),authority["result"]["effort"],"source summary")
    panel=c.policies()[2]
    bills={k:v.read(folder/("cost/"+k+".json")) for k in SCOPES}
    result=evaluate(bills,full,panel,v.read(v.ROOT/v.INV))
    stable()
    return result

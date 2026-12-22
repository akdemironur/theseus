"""Reviewed public reference property. These functions emit text and mathematical data only."""
from pathlib import Path
import re
import sys

ROOT = Path.cwd()
BASE = "verification/deterministic/"
SELF = BASE+"b1_mode_pure.py"
BOUNDS = "tests/framework/pure/ScalarBounds.lean"
FUZZ = ("linear_reference scalar_comparison source_views comparison_cases proof_campaign "
        "proof_dynamic proof_fifo proof_guard proof_list proof_loop proof_mini proof_history "
        "proof_queue proof_refarray proof_reverse proof_ring proof_scalar proof_search proof_unique").split()
SCRIPTS = ["axiom_report","framework_measure"]
FILES = [SELF,BOUNDS,"tests/LogicDependencies.lean","fuzz/Normal.lean","Theseus/Framework/Pure.lean",
         *("fuzz/"+m+".py" for m in FUZZ), *("scripts/"+m+".py" for m in SCRIPTS)]
# Distinguish this new capability from both earlier reference campaigns and
# the fixed public scalar counterexamples. The assist is charged to Body.
MODE = "pure"
FAMILY = "reference"
SEED = 122107
EDGES = [(1,2,1),(3,20,7)]
CHECKS = ["stale-source","changed-declaration","reject_return","reject_cell","reject_range","probe_range",
          "missingLower","missingUpper","missingNonneg","missingWithin"]
SDK = ["Theseus.Syntax","Theseus.Framework.Reference","Theseus.Framework.Client","Theseus.Framework.Pure",
       "Theseus.Logic","Theseus.Run"]
SHAPES = [0,1,2,3]
SHRINK = (3,20,7)
REPORTS = {
    "Body":("Theseus.Tests.ScalarBounds",["fits",*CHECKS[-4:]]),
    "Audit":("Campaign",["caller","implementation","admissible","inhabited","verified","safe","witness",
                         *CHECKS[2:6]]),
}
ORDER = dict(Program=[],Caller=["Program"],Body=["Program"],Facts=["Program"],
             Link=["Program","Body","Caller","Facts"],Witness=["Program"],
             Audit=["Program","Body","Caller","Facts","Link","Witness"])
CONFIG = dict(mode=MODE,kind="proof",family=FAMILY,fixedSeed=SEED,edges=EDGES,shrink=SHRINK,shapes=SHAPES,
              checks=CHECKS,order=ORDER,sdk=SDK,modules=list(ORDER),reports=REPORTS,bodyClass="assisted",
              rows=["certificate"],mechanism="Theseus.Framework.Pure.Linear.replay",
              rule="Theseus.Tests.ScalarBounds.fits",caller="Campaign.caller",
              link="Campaign.verified",safety="Campaign.safe",witness="Campaign.witness")

def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def library():
    paths = sys.path[:]
    try:
        sys.path[:0] = [str(ROOT/"fuzz"),str(ROOT/"scripts")]
        import linear_reference as lib
    finally:
        sys.path[:] = paths
    for folder,names in (("fuzz",FUZZ),("scripts",SCRIPTS)):
        for m in names:
            need(Path(sys.modules[m].__file__).resolve()==ROOT/folder/(m+".py"),"unreviewed renderer "+m)
    need(lib.ROOT==ROOT and lib.campaign.BOUNDARIES[FAMILY]==EDGES and
         {m:list(ds) for m,ds in lib.ORDER.items()}==ORDER, "renderer policy")
    return lib


def domain(value):
    need(len(value)==3 and all(type(n) is int for n in value),"case coordinates")
    s,n,k = value
    need(0<=s<=3 and 2<=n<=20 and 1<=k<=7, "unsupported reference input")
    return s,n,k


def oracle(value):
    _,n,k = domain(value)
    post = n+k
    # The caller observes both the final cell and returned old value.
    return dict(domain=f"Fits x and x+{k}",inputs=[n],post=post,returned=[post-1],frame=None,
                allowed=[post+(post-1)])


def generate(value):
    lib = library()
    c = lib.campaign.Case(FAMILY,*domain(value))
    need(oracle(value)==c.spec(),"oracle disagreement")
    src = c.render("source")
    roles = lib.plan(c)
    need(list(roles)==list(ORDER)[1:],"role order")
    # Keep the scalar replay group at exactly seven local roots, compatible
    # with scripts/framework_replay.py cases. The bound declarations remain
    # verbatim in Body, including all missing-premise controls and prints.
    before = "import "+lib.BOUNDS+"\n"
    bounds = (ROOT/BOUNDS).read_text()
    need(roles["Body"].count(before)==1 and bounds.startswith("import Theseus.Framework.Pure\n"),
         "bounds placement")
    roles["Body"] = roles["Body"].replace(before,bounds+"\n")
    barrier = "importBarrier [`Caller,`Facts,`Witness] [`"+lib.BOUNDS+"]"
    need(roles["Audit"].count(barrier)==1,"independence check")
    roles["Audit"] = roles["Audit"].replace(barrier,"importBarrier [`Caller,`Facts,`Witness] [`Body]")
    for name,text in roles.items():
        if name!="Audit":
            lib.campaign.screen(text)
        printed = re.findall(r"^#print axioms (\S+)$",text,re.M)
        need(printed==REPORTS.get(name,("",[]))[1],"assumption scope "+name)
    return lib.asdict(c),src,roles

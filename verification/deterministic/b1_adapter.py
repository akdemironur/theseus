"""Five isolated pairs of public clients. No selection or timing decision."""
import json
import re

import b1_projection as b
from b1_projection import ROOT, catalog, n, need, same, digest

TEST = "tests/framework/"
PAIR, CLIENT, VIEWS = (TEST+x+"/" for x in ("pair","clients","views"))
LIB = "Theseus.Library."
DESC = "Theseus.Tests."
AC = "Accumulator.Client."
ON = "Owner.Native."
OP = "Owner.Provider."
OC = "Owner.Client."
INPUT, AUDIT, REG, SEED, LAWS, CTRL = (
    "AdapterInput","AdapterAudit","AdapterPick","AdapterSeed","AdapterLaws","AdapterControl")
NS, NEG = "InstalledPair.", "RejectedPair."
BASIC, BUNDLE, GENERATED = "handwritten", "bundles", "generated"
LIBRARIES = {"queue":"Queue", "unique":"Unique"}
METHODS = {"queue":"construct push pop size destroy", "unique":"empty adopt move get release reset assign self destroy",
           "api-a":"advance get", "api-b":"toOps toActive reset destroy", "candidate":"advance get"}
CONSUMERS = {
    "queue":["ClientA.caller","ClientB.caller"],
    "unique":["Client.callerA","Client.callerB"],
    "api-a":[AC+"step",AC+"refuse"],
    "api-b":[OC+"transferMain",OC+"Recovery.run"],
    "candidate":[AC+"step",AC+"refuse"],
}
OUTPUTS = {
    "queue":[("clientA",0),("clientB",20)], "unique":[("programA",42),("programB",20)],
    "api-a":[("Pair.clientStepA",4),("Pair.clientRefuseA",10)],
    "api-b":[("Pair.clientTransferB",12),("Pair.clientRecoverB",18)],
    "candidate":[("Pair.equalStep",4),("Pair.equalRefuse",10)],
}
OPENS = {"queue":"Theseus.Library.Queue.ClientA Theseus.Library.Queue.ClientB",
         "unique":"Theseus.Library.Unique.Client", "api-a":"AccumulatorClient",
         "api-b":"OwnerLifetime OwnerRecovery","candidate":"AccumulatorClient"}
OLD = {"queue":"Theseus.Library.Queue.Link", "unique":"Theseus.Library.Unique.Link",
       "api-a":"AccumulatorLink", "api-b":"OwnerInstall", "candidate":"EqualLink"}
PRIOR = {"queue":LIB+"Queue.verifiedA","unique":LIB+"Unique.verifiedA",
         "api-a":AC+"Single.stepVerified", "api-b":"Owner.Install.transferVerified",
         "candidate":AC+"Capacity.stepVerified"}
PACK = b.BASE+"packages/"
PINS = {
    "Theseus/Library/Unique/Methods.lean": "5496cc913d699033c7e8e19573d6238e7b76df59bbdec72c5a9b7e95ea31558f",
    "Theseus/Library/Queue/Methods.lean": "57da9dcf77ab6e348115b0855e06fbd9694484f31ca71414005ef1be33a8ad08",
    "Theseus/Library/Queue/Calls.lean": "7ae945dac2ade52861edbc2490a43623291070a431a404edd744946c0efe274e",
    "Theseus/Framework/Structural.lean": "872bf742624d23609e1768ebb7aa789c757b2299e4edec9250f37f117cc05f0e",
    "Theseus/Framework/Wrapped.lean": "64e0f51b2edd5834dd1f6ec8444631e0bfc3cb3dae8fb2de7be8bf7606ef4826",
    "Theseus/Inputs/Queue.lean": "e86f453f8a72bae88b932ba7191f0e57cc4261ec01241f50a73ec0fd0949c0dd",
    "Theseus/Library/Queue/A.lean": "db7e05d358052beb85f2c57a193b9663c722a638030243dd30d2f52a8e4a4de8",
    "Theseus/Library/Queue/B.lean": "aadd3361633ba614cf1dcf49f6c0d1b7e1aea387cfee2249889efb12e5cfce46",
    "Theseus/Library/Queue/ClientA.lean": "c1113013361ef7b65658e8c0daea81d90bf8bfc8aaf55d16bd9cd53fa8101db3",
    "Theseus/Library/Queue/ClientB.lean": "b8117113990afc6e2689f463eaa554659f4827cbc1245fe17e2e1b22c7d084c7",
    "Theseus/Library/Queue/Contract.lean": "3855acee05a366971253513de45d5b57ebcb4b5ea2a5a828a00221cd269e3f6e",
    "Theseus/Library/Queue/Implementation.lean": "da4e5c2c59d7ab43dd97dbe6c60f105ede710a9f8f0f56544c33571277979824",
    "Theseus/Library/Queue/Library.lean": "a05e789a24e554ef5e5349c02707e894950c8834996554bb3df5f321a3f31a51",
    "Theseus/Library/Queue/Link.lean": "f1009a7bfbcaa607b0df2f941982f4cbda7adcab351b6382a52939eb28054654",
    "Theseus/Library/Queue/Links.lean": "37284cf8d93e43a9aed4f3d8c7184b02e2944abc957f55cde95dfa26243b20fa",
    "Theseus/Library/Unique/Client.lean": "e438ef87524b6f00819354b93829d00857535ef951921c143e7db383e58c87d5",
    "Theseus/Library/Unique/ClientEntry.lean": "726d1cfc37a91905cad38b0d44bc57e76f17b9e5af6f4f3b1f83331d1af4a6e7",
    "Theseus/Library/Unique/Implementation.lean": "c173b77c769ec3d2067ba46c4e0d051a1df5537d6a0941dc9e5287bbe7b25c42",
    "Theseus/Library/Unique/Library.lean": "36d9a314e7adeea8864cba5d1720e43eac218809c885136bfa54eb6c3edd10a1",
    "Theseus/Library/Unique/Link.lean": "49da350d188eb96faa69650f34961220505a5e1896d89c43a8b55bb3725c917a",
    "Theseus/Library/Unique/ProgramA.lean": "6e892a613451b30620f0dee8df1e19b4158fbf7c2d6ebfae6d7b39b8c7044e4d",
    "Theseus/Library/Unique/ProgramB.lean": "f8c4d7a040f2474c0a2d3ee44b10d1c7c15680c6287eaaa5362dea64cda3cae7",
    "Theseus/Library/Unique/Spec.lean": "c7327be2cd625308388413724f3bc9834bea934dc1f36217752fe20dcf73502e",
    "examples/deterministic/a/accumulator.hpp": "e81b2bb3a99f80898b6f981c96824d67d69d5b07a38fdfb93f49e804f58bba0a",
    "examples/deterministic/accumulation.hpp": "0ae56f1254d34e164125ab8d781bc2d2a50c9096cdfaac0492dbd74fb82acd16",
    "examples/deterministic/alternative/accumulator.hpp": "24acafc510bf09552f914ab5a4f9b79a178a0f4415a0ac10a26790e184943cf3",
    "examples/deterministic/b/owner.hpp": "78a1ebd09602199dc6b2c5045993884c38623f592044f63d5ad471b573574ad6",
    "examples/deterministic/count.hpp": "1bafdb711a10434beba9c9e5ef3e3853578c100736223d62bb5015b7be8f71e9",
    "examples/deterministic/recover.cpp": "ef6d103ff069c16211d681d0aac5af29bca54e6a17e86315195c23dd33d37823",
    "examples/deterministic/refuse.cpp": "a7a0cb6a431e390bf0e2cdc9bc09ffcad00f6a2c4f5af00c3e1e20e7831abb19",
    "examples/deterministic/step.cpp": "4d29c7bc75a0df4311cb3ccb6498a2b50bbf505ec2411da14acba5807b6a1914",
    "examples/deterministic/transfer.cpp": "5b6dafbe92a2d329966f4e47a87c8fa631e2766bb62090aed9264d723278c300",
    "examples/library/queue.hpp": "537eaab8599a1e089347ed2a05e762b8a7931bd6d4a2fb8ebdf47a58dfc140d3",
    "examples/library/queue_a.cpp": "7f823257f6be8724e88e3c949dc7204f26d87da14e0160fe94cc3c3d6148795e",
    "examples/library/queue_b.cpp": "5e8003cce00e7f56a0c635a746ad97908b5d5c15fc88a290b396fa6e5ba1e587",
    "examples/library/unique_a.cpp": "f98d84fb32db0921a3c56baeb2678251109f3209eab6066a3930a07b4ad3cfc2",
    "examples/library/unique_b.cpp": "4f1213e7315092b9a9be476255057bff7d75b258d16efbd689a9ff1c25e19a38",
    "examples/library/unique_int.hpp": "80a5479fafddb0107247865809ce341c75d1fde2ca01c2974fd043de2b7c5323",
    "tests/framework/Accumulator.lean": "980e3e827838d61d87f5a94f560bc1cc0bd8527cd527eb06ea2733181dca65f5",
    "tests/framework/AccumulatorPublic.lean": "f6a5989f740ff9395b68f2ecee26b9c3d02512d5d2196acd0e3935103877fe1d",
    "tests/framework/OwnerDestroy.lean": "f2ec3b7d93005b410decce743375fbb669fdfea440d11fbd6882eb1b041819fa",
    "tests/framework/clients/AccumulatorBindings.lean": "e28931fa4fdd3662143770a2257c930330949d8cea3ee9e1e00c5df0a41a974a",
    "tests/framework/clients/AccumulatorClient.lean": "92e9e640c4cf156a060cec6f93399036708206890ce0c1c92cbf56831b0ae3ea",
    "tests/framework/clients/AccumulatorLifetime.lean": "504140d7ea9c864d4cdc0b152998cd5902c38a655ec9183c4ef19d75dfc0011b",
    "tests/framework/clients/AccumulatorLink.lean": "c47993893662f7e155237d3cd91ce39b6e9273662ed98251fbca72e39d5fd6d9",
    "tests/framework/clients/AccumulatorMethods.lean": "27fb2ad51d172b0a7e2365d8c2e4fd27692e086fe4de616fe9f3beadfc7dee56",
    "tests/framework/clients/OwnerClient.lean": "51b88710b183393fb850342288696b6285827b503921a0fad8cd735f95d3980e",
    "tests/framework/clients/OwnerComplete.lean": "91cad282605b4942af6c2e1ea928d46937ba2a2c9cefeab83494f4e707e0a4e7",
    "tests/framework/clients/OwnerInstall.lean": "4d04fd6e191dc7c552c18e5db7f8070c08f97a624fe18541f966cdac6ac6600a",
    "tests/framework/clients/OwnerLifetime.lean": "b70252600c33dd8f72bd7f7c5e7fa8e32f92e5f49e5152565e99fb91ca12a25e",
    "tests/framework/clients/OwnerProvider.lean": "bb95200243f6ecb541ce4094537f3cb2135b39c4049ce97af21280b9b628cd5d",
    "tests/framework/clients/OwnerPublic.lean": "005bee59bf61365a0e5f11152ce566c4e751e6532df36a8a2e63baddb2c4e647",
    "tests/framework/clients/OwnerRecovery.lean": "1f6d541c198390adf32d3ed6702e6cb9756a52ff272b2d06db7ca4724b1b4e94",
    "tests/framework/clients/OwnerSingle.lean": "146343f36baa289415a5a070dc9e17cdd151326aff8474ecc68197465378fec8",
    "tests/framework/clients/OwnerTransfer.lean": "50e5673d48586f5daa691455e9bb20465d7fbd5752d0baf4dd85a468eee8f928",
    "tests/framework/edits/Replace.lean": "83f7f2c1e9725c8d98926f8ca45206a8c19d6e6541d43bdb10d5c5a4b10c5a3a",
    "tests/framework/edits/Reset.lean": "2b9f72902b7c3bdbb8ac01f907b0ea82f908a44631d1fe7db0f9a3481f82d360",
    "tests/framework/pair/CompareAMatch.lean": "d02d262707fbac07374d45f21c0d73cb23a5e693d76546fa1838455b0bfb376c",
    "tests/framework/pair/CompareAPrivate.lean": "ed524b37f8c74f87af9a35563998d6a2bae517fb4e4eea6a7dad4e37878b4d57",
    "tests/framework/pair/CompareCountdownMatch.lean": "da087e9615e5ffa6c79d5ae140a98ebac62d454f9ae556470d174ed647346029",
    "tests/framework/pair/CompareCountdownPrivate.lean": "c013bed4a869024fd9c71cee1c036a92c81fe0ecb5faefb24daf71d3545e77e2",
    "tests/framework/pair/CompareCountdownRule.lean": "998fc11ce1cd29cbcf407d9d5cf62cbf039fd64c9ca4b90c700229615de0a81d",
    "tests/framework/pair/CompareCountdownSearch.lean": "ddd28df8572bbee3fe9bfe5008149e2822a7923518dddc034e9812b0850ebf08",
    "tests/framework/pair/EqualBindings.lean": "61d347ef15608c5c4f426d54d0d0a664cb565951f28d7872019b030309d662cd",
    "tests/framework/pair/EqualLifetime.lean": "1224da5ac8be9f393306cd1e1aededd14651717e70739da4cb0ef5a9aefa17df",
    "tests/framework/pair/EqualLink.lean": "4ca9387e41a0c6eacefb3ea08c3ea5f316a5e13e7165dc2e28b5cc2b2f59975b",
    "tests/framework/pair/EqualProvider.lean": "8e1851d29632094c14eb93da0321d2a39484659f75a9305c0a987403f013b50a",
    "tests/framework/pair/EqualResults.lean": "f4df9f794467818acb84060b0b60b19d55d09a08b76fb9e9edfc71e9aac062e7",
    "tests/framework/pair/equal/accumulator.hpp": "fbc39491b567683f1acee4d19b07a23d25d247adf5238f3dea1f26cc8f826c0b",
    "tests/framework/views/DirectQueue.lean": "5e9796f4c69595299cf9d4fec557719635ccfa3e97462868ecf8089cff2147e9",
    "tests/framework/views/DirectUnique.lean": "1ac0678212e5612d32b432be88be17cc72824bab46dea9939a4b5b4580befda6",
    "tests/framework/views/QueueDescription.lean": "51df572196fba26eb83215f5f1fe76aeffeeb025d7d4d4cc401e4044398779c9",
    "tests/framework/views/Unique.lean": "7a628db633320f2b29199cb7d411c6c064c3946a38d9bdddeec8a4059baf44a7",
    "verification/deterministic/packages/A.json": "78e785ea56d262840c70405045988746acbb067c673747341d539f61777725aa",
    "verification/deterministic/packages/B.json": "d4b7a598ab34c129b6db7c7a7e3635fac32651f4a12e5f5c35b795677b1b61be",
}


def read(path):
    data = (ROOT/path).read_bytes()
    same(b.cov.digest(data),PINS[path],"adapter input "+path)
    return data.decode()


def before(src, token):
    same(src.count(token),1,"adapter cut "+token)
    return src[:src.index(token)]


def after(src, token):
    return src[len(before(src,token))+len(token):]


def cut(src, first, last):
    return before(src,last)[len(before(src,first)):]


def rename(src,a,c):
    same(src.count(a),1,"adapter replacement "+a)
    return src.replace(a,c)


def imports(*mods):
    return "".join("import "+m+"\n" for m in mods)+"\n"


def prints(names):
    return "".join("#print axioms "+name+"\n" for name in names)


def library(site):
    return LIB+LIBRARIES[site]+"." if site in LIBRARIES else ""


def packages(site):
    return [] if site in LIBRARIES else [PACK+("B" if site=="api-b" else "A")+".json"]


def units(site):
    """Use exactly the independent packages. The current A binding selects both layouts."""
    if not packages(site):
        return {}
    units = json.loads(read(packages(site)[0]))["translations"]
    if site=="candidate":
        equal = []
        for rec,stem in zip(units[:3],["A","Step","Refuse"],strict=True):
            includes = [rec["includes"][0],PAIR+"equal"]
            headers = [rec["headers"][0],PAIR+"equal/accumulator.hpp",rec["headers"][2]]
            equal.append(dict(rec,mod="Equal"+stem,decl="Pair.equal"+stem,includes=includes,headers=headers))
        units = units + equal
    result = {}
    for rec in units:
        name,client,headers = rec["mod"],rec["client"],rec["headers"]
        files = ([client] if client else [])+headers
        mode = ["--link",headers[0]] if client else ["--library"]
        flags = [*mode,"--declarations",*(v for root in rec["includes"] for v in ("--include",root))]
        need(name not in result,"repeated native module")
        result[name] = dict(definition=rec["decl"],files=files,flags=flags)
    return result


def dependencies():
    """Build only the literal project import closure of each selected template."""
    graph,native = b.support("direct-adapters")
    same(native,{},"unexpected translation")
    local = {}
    for kind in ("A","B"):
        for rec in json.loads(read(PACK+kind+".json"))["parts"]:
            for mod in rec["modules"]:
                local[mod] = rec["root"]
    for mod in ("EqualBindings EqualLifetime EqualProvider EqualLink CompareAPrivate CompareCountdownPrivate "
                "CompareCountdownRule CompareCountdownSearch CompareCountdownMatch").split():
        local[mod] = PAIR[:-1]
    for site in ("api-b","candidate"):
        for m,u in units(site).items():
            need(m not in graph and m not in local,"binding collision "+m)
            native[m] = u
            graph[m] = dict(base="@translations",path=m+".lean",imports=["Theseus.Declarations"],compile=True)

    def visit(name):
        if name in graph or name.partition(".")[0] in catalog.EXTERNAL:
            return
        if name in local:
            base = local[name]
            path = base+"/"+name+".lean"
        else:
            base,path = catalog.source(name)
        imps = catalog.imports(name,path)
        for child in imps:
            visit(child)
        active = name in local or name in catalog.SUPPORT or any(graph.get(c,{}).get("compile") for c in imps)
        graph[name] = dict(base=base,path=path,imports=imps,compile=active)
    for name in ["Theseus.Declarations","tests.framework.AuditParts","Theseus.Logic.Changes",
                 "AccumulatorLink","EqualLink","OwnerComplete","CompareAPrivate","CompareCountdownMatch"]:
        visit(name)
    return graph,native


def tracked(site):
    """The original Queue and Unique headers and both committed native translations."""
    if site not in LIBRARIES:
        return {}
    head = "examples/library/"+("queue.hpp" if site=="queue" else "unique_int.hpp")
    result = {library(site)+"Library":[head]}
    for c in "AB":
        result[library(site)+("" if site=="queue" else "Program")+c] = [
            "examples/library/"+site+"_"+c.lower()+".cpp",head]
    return result


def archives(site,arm):
    items = set(packages(site))
    if site in LIBRARIES:
        if arm==GENERATED:
            items.add(VIEWS+("QueueDescription.lean" if site=="queue" else "Unique.lean"))
    elif site=="api-b":
        items.update([CLIENT+"OwnerInstall.lean",CLIENT+"OwnerComplete.lean"])
    elif site=="api-a":
        items.add(CLIENT+"AccumulatorLink.lean")
        if arm==GENERATED:
            items.add(PAIR+"CompareAMatch.lean")
    else:
        items.update([PAIR+"EqualLink.lean",PAIR+"EqualResults.lean"])
    return items


def laws(site):
    if site in LIBRARIES:
        name = LIBRARIES[site]
        path = VIEWS+("QueueDescription.lean" if site=="queue" else "Unique.lean")
        text = before(read(path),"theorem callerA :")
        if site=="queue":
            # Queue imports two prior completed links. Depend only on its actual prerequisites.
            text = rename(text,"import Queue\n",imports("Theseus.Framework.Wrapped",
                LIB+"Queue.Implementation",LIB+"Queue.Links",LIB+"Queue.ClientA",LIB+"Queue.ClientB"))
        return text+"end "+DESC+name+"Description\n"
    if site=="api-a":
        text = before(read(PAIR+"CompareAMatch.lean"),"theorem stepMatched ")
        return rename(text,"import AccumulatorLink\n","import AccumulatorBindings\n")+"end Accumulator.Baseline\n"
    return None


def startup(site):
    """Reproduce the lifetime cut under a new name. No old result can be imported here."""
    if site=="api-b":
        s = before(read(CLIENT+"OwnerInstall.lean"),"theorem transferred :")
        s = before(s,"theorem methods ")+"def dest "+after(s,"def dest ")
        body = cut(read(CLIENT+"OwnerComplete.lean"),"def script :", "theorem recovered :")
        s = "import OwnerRecovery\n"+s+body
        ns = "Owner.Install"
    else:
        candidate = site=="candidate"
        src = PAIR+"EqualLink.lean" if candidate else CLIENT+"AccumulatorLink.lean"
        s = before(read(src),"theorem stepComplete :")
        ns = AC+("Capacity" if candidate else "Single")
    s = re.sub("^#print axioms .+\n","",s,flags=re.M)
    return rename(s,"namespace "+ns,"namespace "+ns+".Startup")+"end "+ns+".Startup\n"


# Only explicitly named local proofs. The same search operates on the actual
# operation slots in the application and in the two refusal controls.
PICK = """import Lean

namespace AdapterPick
open Lean Meta Elab Tactic

elab "adapter_pick " mode:ident " [" args:ident,* "]" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  if target.hasExprMVar then throwError "open operation type"
  let mut found : Array FVarId := #[]
  for id in args.getElems do
    let x ← getFVarId id
    let ty := (← instantiateMVars (← x.getType)).consumeMData
    if ty.hasExprMVar || !(← isProp ty) then throwError "expected a checked operation"
    if ty.getAppFn.constName? == target.getAppFn.constName? then
      if ← isDefEq target ty then found := found.push x
  if mode.getId == `pick then
    unless found.size == 1 do throwError "expected one registered law for {target}, found {found.size}"
    goal.assign (mkFVar found[0]!)
    replaceMainGoal []
  else
    unless (mode.getId == `missing && found.size == 0) ||
        (mode.getId == `ambiguous && found.size == 2) do
      throwError "unexpected number of applicable registrations"
    let some head := target.getAppFn.constName? | throwError "expected a named operation"
    logInfo m!"adapter {mode.getId} {head} {found.size}"

end AdapterPick
"""


def pick(names, probe=False):
    local = ["law"+str(i) for i in range(len(names))]
    rules = ", ".join(reversed(local))
    s = "".join(f"  have {name} := {v}\n" for name,v in zip(local,names,strict=True))
    if not probe:
        return s+f"  constructor <;> adapter_pick pick [{rules}]\n"
    missing = ", ".join(reversed(local[1:]))
    return s+f"""  constructor
  · have alternate := ops.{names[0].split(".")[-1]}
    fail_if_success adapter_pick pick [{missing}]
    adapter_pick missing [{missing}]
    fail_if_success adapter_pick pick [{rules}, alternate]
    adapter_pick ambiguous [{rules}, alternate]
    adapter_pick pick [{rules}]
  all_goals adapter_pick pick [{rules}]
"""


def program(site,i):
    p,z = OUTPUTS[site][i]
    return library(site)+p,z


def target(site,i):
    p,z = program(site,i)
    return f"Theseus.Logic.VerifiedMain {p} (· = {z}) (fun _ => False)"


def open_names(site):
    if site in LIBRARIES:
        return f"open Theseus Theseus.Logic Theseus.Library.{LIBRARIES[site]}\n"
    if site=="api-b":
        return ("open Theseus Theseus.Framework Theseus.Logic Owner Owner.Client Owner.Native Owner.Provider\n"
                "open OwnerReset OwnerDestroy Owner.Install.Startup\n")
    return ("open Theseus Theseus.Framework Theseus.Logic Accumulator Accumulator.Client Accumulator.Client.Native\n"
            "open "+("Accumulator.Client.Capacity Accumulator.Client.Capacity.Startup Accumulator.Equal"
                     if site=="candidate" else "Accumulator.Client.Single Accumulator.Client.Single.Startup")+"\n")


def generated(site):
    if site in LIBRARIES:
        namespace = DESC+LIBRARIES[site]+"Description"
        statement = f"(link : Header.Linked library p) : Spec p {namespace}.generated"
        law = "("+namespace+".checked link)"+(".sequential" if site=="queue" else "")
    elif site=="api-b":
        return ("theorem build {p : Program} (installed : Installed Pair.b p Move.localIds)\n"
                "    (src : Source.Selected p Source.rest) (dtor : dropB.In p 0 1) :\n"
                "    Use p names concrete := by\n"+pick(["installed.ops","active","resetIn src dtor","destroyIn dtor"]))
    elif site=="candidate":
        statement = "(link : Header.Linked Pair.equalA p) : Spec p Equal.advance.key Equal.get.key Equal.view"
        law = "Accumulator.Comparison.matched link"
    else:
        statement = "(link : Header.Linked Pair.a p) : Spec p advanceDef.key getDef.key concrete"
        law = "Accumulator.Baseline.matched link"
    return ("theorem build {p : Program} "+statement+" := by\n  have ops := "+law+"\n"+
            pick(["ops."+method for method in METHODS[site].split()]))


def prefix(site,arm):
    needed = OPENS[site].split()
    if site in LIBRARIES:
        name = LIBRARIES[site]
        if arm==BASIC:
            needed.append("Direct"+name)
        needed.extend([library(site)+"Implementation",library(site)+("Links" if site=="queue" else "ClientEntry")])
    else:
        needed.append(SEED)
    if arm==GENERATED:
        if site=="candidate":
            needed.append("CompareCountdownMatch")
        elif site!="api-b":
            needed.append(LAWS)
        needed.append(REG)
    intro = imports(*needed)+"noncomputable section\nnamespace InstalledPair\n"+open_names(site)+"\n"
    if arm==GENERATED:
        intro += generated(site)+"\n"
    elif arm==BUNDLE and site=="api-b":
        intro += "variable {p : Program}\n\n"+cut(read(CLIENT+"OwnerInstall.lean"),"theorem methods ","def dest ")
    return intro


def library_call(site,arm,i):
    letter = "AB"[i]
    call = CONSUMERS[site][i]
    entry = "rfl" if site=="queue" else "entry"+letter
    link = "link"+letter
    if arm==BASIC:
        call = DESC+"Direct"+LIBRARIES[site]+".call"+letter
        methods = [f"({m}_spec {link})" for m in METHODS[site].split()]
        if site=="queue":
            methods[-1] = "(destroy_spec client"+letter+")"
        return call+" (V := concrete) "+entry+"\n    "+" ".join(methods)
    return f"{call} {entry} ({'build' if arm==GENERATED else 'implementation'} {link})"


def acc_call(site,arm,i):
    cap = site=="candidate"
    p,z = program(site,i)
    name = ("step","refuse")[i]
    client = name+"Open" if cap else ["clientStepA","clientRefuseA"][i]
    link = (["oneChecked","twoChecked"][i] if cap else name+"A_checked")+".link"
    scope = "Equal" if cap else "Single"
    if arm==BASIC:
        view = "Equal.view" if cap else "Accumulator.concrete"
        keys = "Equal.advance.key Equal.get.key" if cap else "advanceDef.key getDef.key"
        spec = (f"(show Spec {p} {keys} {view} from\n"
                f"    ⟨{scope}.advanceRule {link}, {scope}.getRule {link}⟩)")
    else:
        spec = f"({'build' if arm==GENERATED else scope+'.spec'} {link})"
    return (f"theorem paid{'AB'[i]} : Complete {p} {z} {7+i} :=\n"
            f"  {client} {spec} {name}Lifetime (by decide)\n\n")


def owner_call(arm,i):
    stem = ["transfer","recover"][i]
    p,z = program("api-b",i)
    code = f"theorem paid{'AB'[i]} : Complete {p} {z} "+("26\n    (Recovery.event names both ++ disposed names src occupied)"
            if i else "15 (disposed names src dst)")+" := by\n"
    arg = stem+"Ops"
    if arm!=BUNDLE:
        selected = "selected"+stem.capitalize()
        code += f"  have d : dropB.In {p} 0 1 := ⟨rfl,rfl,rfl,⟨rfl,rfl⟩⟩\n"
        if arm==GENERATED:
            arg = f"(build Native.{stem} {selected} d)"
        else:
            arg = f"(V := concrete) ⟨Native.{stem}.ops, active, resetIn {selected} d, destroyIn d⟩"
    if not i:
        return code+f"  exact Client.transferMain {arg} Native.plan rfl singleStart (by change 10+5 ≤ 2^31; decide)\n\n"
    return code+f"""  have startup := bothStart
  rw [Owner.Install.Startup.source] at startup
  exact Recovery.run {arg} script legal startup (by decide) (by change 11+15 ≤ 2^31; decide)

"""


def application(site,arm):
    parts = {"setupAndInstall":prefix(site,arm)}
    for i,letter in enumerate("AB"):
        body = ""
        if site in LIBRARIES:
            value = library_call(site,arm,i)
        else:
            body = owner_call(arm,i) if site=="api-b" else acc_call(site,arm,i)
            value = "paid"+letter+".verified"
        parts["client"+letter] = body+f"theorem verified{letter} : {target(site,i)} :=\n  {value}\n\n"
    names = ["verifiedA","verifiedB"]
    if site not in LIBRARIES:
        names.extend(["paidA","paidB"])
    if arm==GENERATED:
        names.append("build")
    elif site=="api-b" and arm==BUNDLE:
        names.extend(["methods","transferOps","recoverOps"])
    parts["inspection"] = "end InstalledPair\n\n"+prints(NS+name for name in names)
    return parts


def public_spec(site):
    if site in LIBRARIES:
        return "{p : Program} {V : View}", "Spec p V", library(site)+("Construct" if site=="queue" else "Empty")
    if site=="api-b":
        return "{p : Program} {a : Names} {V : View}", "Client.Use p a V", OC+"Ops"
    return ("{p : Program} {a g : String} {S : Type} {V : View S}", "Spec p a g V", "Accumulator.Advance")


def post(site):
    """The same argument from each actual observer post, with no extra execution premise."""
    if site=="queue":
        return ("{V : View} {s : Site} {g n : Nat} {xs : List Int}",
                "(V.obj s g n).result γ m xs (.num xs.length) 1 (fun _ => False) unitR",
                "Theseus.Logic.Indexed.View.result", "facts.2.2.2")
    if site=="unique":
        return ("{V : View} {s : Site} {q : Point}", "Theseus.Library.Unique.observed V γ m s q","Theseus.Library.Unique.observed","facts.2.2.2.2")
    if site=="api-b":
        return ("{V : View} {s : Library.Unique.Site} {h : Library.Unique.Holding}",
                "kept V γ m s h (Library.Unique.ptr (Library.Unique.targetOf h))","kept","facts.2.2.2.2")
    return ("{S : Type} {V : View S} {s : S} {n : Int}",
            "result V γ m s n (.num n) (fun _ => False)","result","facts.2.2.2.2")


def controls(site):
    old = OLD[site]
    prologue = imports(INPUT,REG,old)
    if site=="candidate":
        prologue = imports(INPUT,REG,old,"AccumulatorLink")
    out = prologue+"noncomputable section\nnamespace RejectedPair\nopen Theseus Theseus.Logic Iris Iris.BI\n"
    out += "open "+(library(site)[:-1] if site in LIBRARIES else "Owner" if site=="api-b" else "Accumulator")+"\n"
    out += "local bi (IProp CppGF)\n\n"
    context,spec,_ = public_spec(site)
    out += f"theorem selection {context} (ops : {spec}) : {spec} := by\n"
    out += pick(["ops."+name for name in METHODS[site].split()],True)+"\n"
    context,ensures,term,effect = post(site)
    same_frame = ("eff.other j live (fun h => h) (by simp)" if site=="unique" else
                  "eff.same j live (fun h => h)")
    out += f"""variable {context} {{γ : GName}} {{m out : Memory}} {{e : Exit}} {{word : Word}}

theorem lostFrame (j : Nat) (live : j < m.blocks.size)
    (changed : out.blocks[j]? ≠ m.blocks[j]?) :
    {ensures} e out word ⊢ False := by
  unfold {term}
  iintro ⟨%facts,H⟩
  have eff := {effect}
  exact False.elim (changed ({same_frame}))

theorem wrongCharge (wrong : out.blocks.size ≠ m.blocks.size + 1) :
    {ensures} e out word ⊢ False := by
  unfold {term}
  iintro ⟨%facts,H⟩
  exact False.elim (wrong {effect}.size)

theorem registered : {target(site,0)} := InstalledPair.verifiedA
theorem indirect : {target(site,0)} := by
  have offered := registered
  adapter_pick pick [offered]
theorem old : {target(site,0)} := {PRIOR[site]}

"""
    names = ["selection","lostFrame","wrongCharge","registered","indirect","old"]
    if site=="candidate":
        out += "open Theseus.Framework\n"+cut(read(PAIR+"EqualResults.lean"),"private def updateOp ","def shifted :=")
        out += "theorem previous : "+target("api-a",0)+" := Accumulator.Client.Single.stepVerified\n\n"
        out += """theorem prices :
    Accumulator.Client.Capacity.Startup.stepLifetime.installed.blocks.size =
      Accumulator.Client.Single.stepLifetime.installed.blocks.size ∧
    Accumulator.Client.Capacity.Startup.refuseLifetime.installed.blocks.size =
      Accumulator.Client.Single.refuseLifetime.installed.blocks.size := by
  constructor
  · exact Accumulator.Client.Capacity.Startup.stepLifetime.slots.trans
      Accumulator.Client.Single.stepLifetime.slots.symm
  · exact Accumulator.Client.Capacity.Startup.refuseLifetime.slots.trans
      Accumulator.Client.Single.refuseLifetime.slots.symm

"""
        names.extend(["stale","previous","prices"])
    return out+"end RejectedPair\n\n"+prints(NEG+name for name in names)


def clients(site):
    return [library(site)+name for name in CONSUMERS[site]]


def old(site):
    if site in LIBRARIES:
        return [library(site)+"verified"+k for k in "AB"]
    if site=="api-b":
        return ["Owner.Install."+k for k in ("transferVerified","transferred","recovered","recoverVerified")]
    return [AC+s+"."+n+suffix for s in ("Single","Capacity") for n in ("step","refuse")
            for suffix in ("Complete","Verified")]


def roles(site,arm):
    auto = arm==GENERATED
    provider = []
    if site in LIBRARIES:
        scope = library(site)
        view = [scope+"concrete"]
        op = [scope+t+("_certified" if site=="queue" and auto else "_spec")
              for t in METHODS[site].split()]
        if auto:
            desc = DESC+LIBRARIES[site]+"Description."
            view = [desc+"generated",desc+("generatedEq" if site=="queue" else "generated_eq")]
            provider = [desc+"checked",scope+("certified" if site=="queue" else "implementation")]
        elif arm==BUNDLE:
            provider = [scope+"implementation"]
        else:
            provider = [DESC+"Direct"+LIBRARIES[site]+".call"+k for k in "AB"]
    elif site=="api-b":
        view = [OP+"concrete"]
        op = ["Owner.Move.transferRule",OP+"getRule",OP+"resetIn",OP+"destroyIn"]
        provider = [ON+"transfer",ON+"recover"]
        if arm==BUNDLE:
            provider.append(NS+"methods")
    else:
        cap = site=="candidate"
        view = ["Accumulator.Equal.view" if cap else "Accumulator.concrete"]
        prefix = "Accumulator.Equal." if cap else AC+"Single."
        op = [prefix+s for s in (["run","observe"] if cap else ["stepRun","getRun"])]
        if auto:
            provider = ["Accumulator."+("Comparison." if cap else "Baseline.")+"matched",
                        "Accumulator.Comparison.derive","Accumulator.Comparison.sound"]
        else:
            op.extend([prefix+"advanceRule",prefix+"getRule"])
            provider = [prefix+"spec"] if arm==BUNDLE else [prefix+"advanceRule",prefix+"getRule"]
    if auto:
        provider.append(NS+"build")
    links = [NS+"verified"+k for k in "AB"]
    if site not in LIBRARIES:
        links.extend(NS+"paid"+k for k in "AB")
    return dict(view=view,operation=op,provider=provider,client=clients(site),link=links)


def required(site,arm,i):
    """Require the actual actor and method links, not just a shared result type."""
    r = roles(site,arm)
    p = r["provider"]
    if site=="api-b" or (site in LIBRARIES and arm==BASIC):
        p = [p[i],*p[2:]]
    base = [*r["view"],*r["operation"],*p,program(site,i)[0],clients(site)[i]]
    if site in LIBRARIES:
        return base+[library(site)+"link"+"AB"[i]]
    base.append(NS+"paid"+"AB"[i])
    if site=="api-b":
        base += ["Owner.Install.Startup."+["singleStart","bothStart"][i],
                 "Owner.Install.Startup.declare","Owner.Client.Complete.verified"]
    else:
        cap = site=="candidate"
        base += [AC+("Capacity." if cap else "Single.")+"Startup."+["stepLifetime","refuseLifetime"][i],
                 AC+"Complete.verified",AC+"Native.Checked.entry",
                 AC+(["Capacity.stepOpen","Capacity.refuseOpen"] if cap else
                     ["Native.clientStepA","Native.clientRefuseA"])[i]]
    return list(dict.fromkeys(base))


def forbidden(site,arm):
    names = [NEG[:-1],"Theseus.Library.Execution.witness",*old(site)]
    if arm!=GENERATED:
        names.append(NS+"build")
    if site in LIBRARIES:
        if arm!=GENERATED:
            names.append(DESC+LIBRARIES[site]+"Description")
        if arm!=BASIC:
            names.append(DESC+"Direct"+LIBRARIES[site])
        if arm==BASIC or (site=="queue" and arm==GENERATED):
            names.append(library(site)+"implementation")
    elif site=="api-b":
        names += ["Owner.Install.transferOps","Owner.Install.recoverOps"]
        if arm!=BUNDLE:
            names.append(NS+"methods")
    else:
        s = "Accumulator.Equal." if site=="candidate" else AC+"Single."
        if arm!=BUNDLE:
            names.append(s+"spec")
        if arm==GENERATED:
            names += [s+"advanceRule",s+"getRule"]
        else:
            names += ["Accumulator.Comparison","Accumulator.Baseline"]
        if site=="candidate":
            names += [AC+"Single.spec",AC+"Single.lifetime","Pair.clientStepA","Pair.clientRefuseA",
                      "Accumulator.advance","Accumulator.update","Accumulator.get"]
        names += ["Accumulator.Alt","Pair.alternative"]
    return names


def public(site):
    if site in LIBRARIES:
        scope = library(site)
        return [scope+"Spec"],[scope+name for name in ("concrete","implementation","library","linkA","linkB")]
    if site=="api-b":
        return [OC+s for s in ("Ops.send","Ops.read","Use.destroy")],[
            "Owner.Provider","Owner.Native","Owner.Install","Owner.Move","OwnerDestroy","OwnerReset","Pair"]
    return ["Accumulator.Spec.advance","Accumulator.Spec.get",AC+"Lifetime.leave"],[
        "Accumulator.Equal","Accumulator.concrete","Accumulator.Ready",AC+"Single",AC+"Native","Pair"]


def challenges(site):
    values = {"selection:ambiguous-registry":["selection"], "selection:missing-registry":["selection"],
              "proof:lost-frame":["lostFrame"],"proof:wrong-charge":["wrongCharge"],
              "audit:private-registration":["indirect","registered"],"audit:old-provider":["old"]}
    if site=="candidate":
        values["audit:old-provider"].extend(["stale","previous","prices"])
    return {k:[NEG+n for n in entries] for k,entries in values.items()}


def names(roots,quote="``"):
    return "["+",".join(quote+s for s in roots)+"]"


def event(site,arm):
    return "checked adapter "+site+" "+arm


def audit(site,arm,modules):
    """The controls deliberately import the prior provider results after the client links."""
    actual = roles(site,arm)
    requested = list(dict.fromkeys(q for v in actual.values() for q in v))
    selected = [m for m in modules if m not in (REG,CTRL)]
    control = list(dict.fromkeys(q for v in challenges(site).values() for q in v))
    opening,hidden = public(site)
    text = imports(INPUT,*(m for m in modules if m!=INPUT),"tests.framework.AuditParts")+"""namespace AdapterAudit
open Lean Theseus.Tests
set_option maxHeartbeats 20000000

private def reject (env : Environment) (entry banned : Name) : CoreM Unit := do
  checkPass env [entry] [] [banned]
  try
    checkPass env [entry] [banned] []
  catch ex =>
    unless (← ex.toMessageData.toString).endsWith s!"depends on forbidden {banned}" do
      throw ex
    logInfo m!"rejected {entry} via {banned}"
    return
  throwError "accepted the dependency {banned} through {entry}"

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
"""
    text += f'  let ban := {names(forbidden(site,arm),"`")}\n'
    for i in range(2):
        public_root = clients(site)[i]
        banned = [*hidden,clients(site)[1-i],NS[:-1],NEG[:-1]]
        text += f'  checkPass env [``{public_root}] {names(banned,"`")} {names(opening)}\n'
        other = [program(site,1-i)[0],NS+"verified"+"BA"[i]]
        text += (f'  checkPass env [``{NS}verified{"AB"[i]}] (ban ++ {names(other)})\n'
                 f'    {names(required(site,arm,i))}\n')
    text += f'  checkParts env {names(selected,"`")} ban {names(requested)}\n'
    text += f'  checkParts env [`{CTRL}] [] {names(control)}\n'
    text += "  checkPass env [``RejectedPair.indirect] [] [``RejectedPair.registered, ``InstalledPair.verifiedA]\n"
    if site=="candidate":
        text += """  checkPass env [``Accumulator.Client.Capacity.same] []
    [``Pair.equalStep,``Pair.equalRefuse,``Pair.clientStepA,``Pair.clientRefuseA]
  checkPass env [``RejectedPair.prices] []
    [``Accumulator.Client.Capacity.Startup.stepLifetime,``Accumulator.Client.Capacity.Startup.refuseLifetime,
     ``Accumulator.Client.Single.stepLifetime,``Accumulator.Client.Single.refuseLifetime]
"""
    for entry,banned in rejections(site):
        text += f"  reject env ``{entry} ``{banned}\n"
    return text+f'  logInfo "{event(site,arm)}"\nend AdapterAudit\n'


def rejections(site):
    hidden = roles(site,BUNDLE)["view"][0]
    roots = [(NEG+"indirect",hidden),(NEG+"old",PRIOR[site])]
    if site=="candidate":
        roots.append((NEG+"previous",AC+"Single.spec"))
    return roots


def design(site,arm):
    texts = {}
    if site not in LIBRARIES:
        texts[SEED] = startup(site)
    if arm==GENERATED:
        extra = laws(site)
        if extra:
            texts[LAWS] = extra
        texts[REG] = PICK
    texts[INPUT] = "".join(application(site,arm).values())
    texts.setdefault(REG,PICK)
    texts[CTRL] = controls(site)
    texts[AUDIT] = audit(site,arm,list(texts))
    return texts


def boundaries(site,arm,texts,case):
    active = b.links.restrict(INPUT,case["graph"],case["native"])
    same(case["order"][:len(active["order"])], active["order"],"order before link")
    same(sorted(set(active["graph"]) & set(texts)),sorted(list(texts)[:list(texts).index(INPUT)+1]),"application imports")
    same(case["native"],units(site),"native inventory")
    same(active["native"],case["native"],"delayed translation")
    need(OLD[site] in case["graph"] and OLD[site] not in active["graph"],"old result placement")
    need({"OwnerInstall","OwnerComplete","AccumulatorLink","EqualLink","EqualResults",
          LIB+"Queue.Link",LIB+"Unique.Link","DirectQueueLink","DirectUniqueLink",
          "QueueDescription","Unique","Queue"}.isdisjoint(active["graph"]),"previous complete root")
    for name in OPENS[site].split():
        live = n.phases.closure(active["graph"],name)
        forbidden = set(texts)|set(case["native"])|set(tracked(site))|{"OwnerNative","OwnerSingle",
            "OwnerProvider","OwnerTransfer","Accumulator","AccumulatorBindings","AccumulatorMethods",
            "EqualBindings","EqualProvider","CompareCountdownPrivate","CompareAPrivate",
            LIB+"Queue.Implementation",LIB+"Unique.Implementation"}
        need(name in active["graph"] and live.isdisjoint(forbidden),"open caller has provider dependencies")
    for m in (CTRL,AUDIT):
        need(INPUT in n.phases.closure(case["graph"],m),"detached module")
    same(REG in active["graph"],arm==GENERATED,"local registry placement")


def source_inventory(site,arm,case):
    ref = archives(site,arm)
    files = {f for rec in case["native"].values() for f in rec["files"]}|ref
    for m,paths in tracked(site).items():
        path = case["graph"][m]["path"]
        stamped = re.findall("^-- ([^ ]+/[^ ]+) SHA256 ([0-9a-f]{64})$",read(path),re.M)
        same(stamped,[(p,PINS[p]) for p in paths],"translated source "+m)
        files.update(paths)
    files.update(row["path"] for row in case["graph"].values() if row["path"] in PINS)
    for path in files:
        same(digest(ROOT/path),PINS[path],"adapter prerequisite "+path)
    return files


def reports(site,arm,texts,logs):
    summaries = {}
    for module,src in texts.items():
        if module==AUDIT:
            continue
        expected = re.findall(r"^#print axioms (\S+)$",src,re.M)
        actual = []
        lines = logs[module].splitlines()
        if module==CTRL:
            head = public_spec(site)[-1]
            same(lines[:2],[f"adapter missing {head} 0", f"adapter ambiguous {head} 2"],"registry refusals")
            lines = lines[2:]
        for line in lines:
            hit = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
            need(hit is not None,"unexpected adapter log "+module)
            axs = hit[2].split(", ") if hit[2] else []
            need(set(axs)<={"propext","Quot.sound","Classical.choice"} and len(axs)==len(set(axs)),"assumptions")
            actual.append([hit[1],axs])
        same([row[0] for row in actual],expected,"adapter theorem receipts")
        summaries[module] = actual
    checks = logs[AUDIT].splitlines()
    required_lines = ["rejected "+entry+" via "+banned for entry,banned in rejections(site)]+[event(site,arm)]
    same(checks[-len(required_lines):],required_lines,"dependency refusals")
    for line in checks[:-len(required_lines)]:
        hit = re.fullmatch(r"proof occurrence (.+) in (\S+) also resolves in (\S+)",line)
        need(hit and hit[2] in set(texts)-{AUDIT,REG} and hit[2]!=hit[3],"unreviewed audit output")
    return dict(reports=summaries,checks=checks,registry=logs[CTRL].splitlines()[:2])


# Disjoint subsets of the charged provider files. Keep setup, other operations,
# callers and excluded helper lines in the upfront amount, never as a saving.
SLICES = {
    "queue":{
        "Theseus/Library/Queue/Calls.lean":("94-105 118-143","84-93"),
        "Theseus/Library/Queue/Methods.lean":("70-101 138-140","63-69 135-137"),
    },
    "unique":{"Theseus/Library/Unique/Methods.lean":("75-100","33-49")},
    "api-a":{CLIENT+"AccumulatorMethods.lean":("21-37 43-59","38-42 60-79"),
             PAIR+"CompareAPrivate.lean":("22-41","42-59")},
    "api-b":{CLIENT+"OwnerProvider.lean":("74-134","30-73")},
    "candidate":{PAIR+"EqualProvider.lean":("62-77 84-139","78-83 140-158"),
                 PAIR+"CompareCountdownPrivate.lean":("25-44","45-63")},
}
PAIRING = {"queue":["push","size"],"unique":["reset","get"],"api-b":["reset","get"]}


def price(site,arm,case,texts,raw):
    cpp = {p for group in tracked(site).values() for p in group}
    bill = b.partition(case,texts,INPUT,raw,references=archives(site,arm),sources=cpp)
    parts = application(site,arm)
    same("".join(parts.values()),texts[INPUT],"link slices")
    view = {role:dict(tokens=n.lex(text,".lean"),lines=len(text.splitlines())) for role,text in parts.items()}
    same(sum(v["tokens"] for v in view.values()),raw["generated"][INPUT],"link slice coverage")
    billed = {}
    operations = PAIRING.get(site,["advance","get"])
    methods = {role:0 for role in operations}
    active = b.links.restrict(INPUT,case["graph"],case["native"])
    upstream = {}
    for m,item in active["graph"].items():
        if m in active["native"]:
            upstream["native:"+m] = raw["translated"][m]
        elif m in texts:
            upstream["projection:"+m] = raw["generated"][m]
        else:
            upstream[item["path"]] = raw["wholeFiles"][item["path"]]
    for path,pieces in SLICES[site].items():
        if path not in upstream:
            need(path.startswith(PAIR+"Compare") and arm!=GENERATED,"lost method input")
            continue
        lines = read(path).splitlines(True)
        chosen = []
        rows = []
        for role,part in zip(operations,pieces,strict=True):
            for span in part.split():
                i,j = map(int,span.split("-"))
                need(1<=i<=j<=len(lines),"operation extent")
                tokens = n.lex("".join(lines[i-1:j]),".lean")
                chosen.extend(range(i,j+1))
                rows.append([i,j,role,tokens])
                methods[role] += tokens
        need(len(chosen)==len(set(chosen)),"overlapping methods")
        rest = n.lex("".join(line for i,line in enumerate(lines,1) if i not in set(chosen)),".lean")
        same(rest+sum(r[-1] for r in rows),upstream[path],"provider span coverage")
        billed[path] = dict(ranges=sorted(rows),otherTokens=rest)

    def orders(costs):
        # Independent projections of one union. They are neither timing trials
        # nor claims that the remaining upstream declarations were necessary.
        total = sum(upstream.values())
        fixed = total-sum(costs.values())
        need(fixed>=0 and len(costs)==2 and all(v>0 for v in costs.values()),"two additions")
        return dict(setup=fixed,orders=[dict(first=a,firstTotal=fixed+costs[a],then=c,
                    increment=costs[c],union=total) for a,c in (list(costs),list(reversed(costs)))])
    bill["withinApplication"] = dict(closures=upstream,input=view,methodSlices=billed,
        links=orders({k:view[k]["tokens"] for k in ("clientA","clientB")}),methods=orders(methods))
    return bill


class Operations(b.Adapter):
    ROW = "adapter"
    POLICY = "6f5f73afe66d36abebdbc231c528641f56fa5b66e11d1b7860b9115043629943"
    SITES,ARMS = list(METHODS),[BASIC,BUNDLE,GENERATED]
    MEASURED,AUDIT,SELF = INPUT,AUDIT,b.BASE+"b1_adapter.py"

    def support(self):
        return dependencies()

    def endpoints(self,slot):
        return roles(slot["case"],slot["arm"])

    def controls(self,slot):
        return challenges(slot["case"])

    def design(self,folder,slot,deps):
        site,arm = slot["case"],slot["arm"]
        texts = design(site,arm)
        case = b.graph(folder,texts,deps,AUDIT)
        boundaries(site,arm,texts,case)
        return texts,case

    def inputs(self,case,slot,texts):
        return source_inventory(slot["case"],slot["arm"],case)

    def reports(self,case,slot,texts,logs):
        return reports(slot["case"],slot["arm"],texts,logs)

    def prices(self,case,slot,texts,raw):
        return price(slot["case"],slot["arm"],case,texts,raw)


assign = Operations()
project, sources, produce, check = assign.project, assign.sources, assign.produce, assign.check

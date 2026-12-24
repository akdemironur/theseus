"""Queue and Unique at the same indexed public methods and concrete entry programs."""
import b1_projected_laws as l
from b1_projected_laws import Reviewed,read,chunk,unique,prints,add,PARTS,b,need,same

PINS={
    "tests/framework/views/RefineQueue.lean":"1bac63bc51406071153222520bd29dc67e83d3dd010803398d9d61ece7edc620",
    "tests/framework/views/RefineUnique.lean":"aab447bcd70afe3056baa5a7cd3e49c324f8a803d1ead3315a922e30f304983c",
    "Theseus/Framework/Refinement.lean":"b4a2868c1c3b4dcba1995c205fec23759cf4bcdcae731ea80d6a1fa5c98e8d4e",
    "Theseus/Framework/Wrapped.lean":"64e0f51b2edd5834dd1f6ec8444631e0bfc3cb3dae8fb2de7be8bf7606ef4826",
    "Theseus/Logic/IndexedRules.lean":"cfa2fb01cad272fc410eb303ad2ab93afd63b5495ed310093a8865671ca825b2",
    "Theseus/Logic/Slice.lean":"71467827ac6d72c917450051ab9c64fb08592d8a96382f0a93bb647d94e859f9",
    "Theseus/Library/Queue/Implementation.lean":"da4e5c2c59d7ab43dd97dbe6c60f105ede710a9f8f0f56544c33571277979824",
    "Theseus/Library/Queue/Contract.lean":"3855acee05a366971253513de45d5b57ebcb4b5ea2a5a828a00221cd269e3f6e",
    "Theseus/Library/Queue/Links.lean":"37284cf8d93e43a9aed4f3d8c7184b02e2944abc957f55cde95dfa26243b20fa",
    "Theseus/Library/Queue/Library.lean":"a05e789a24e554ef5e5349c02707e894950c8834996554bb3df5f321a3f31a51",
    "Theseus/Library/Queue/ClientA.lean":"c1113013361ef7b65658e8c0daea81d90bf8bfc8aaf55d16bd9cd53fa8101db3",
    "Theseus/Library/Queue/ClientB.lean":"b8117113990afc6e2689f463eaa554659f4827cbc1245fe17e2e1b22c7d084c7",
    "Theseus/Inputs/Queue.lean":"e86f453f8a72bae88b932ba7191f0e57cc4261ec01241f50a73ec0fd0949c0dd",
    "Theseus/Library/Queue/A.lean":"db7e05d358052beb85f2c57a193b9663c722a638030243dd30d2f52a8e4a4de8",
    "Theseus/Library/Queue/B.lean":"aadd3361633ba614cf1dcf49f6c0d1b7e1aea387cfee2249889efb12e5cfce46",
    "Theseus/Library/Unique/Implementation.lean":"c173b77c769ec3d2067ba46c4e0d051a1df5537d6a0941dc9e5287bbe7b25c42",
    "Theseus/Library/Unique/Spec.lean":"c7327be2cd625308388413724f3bc9834bea934dc1f36217752fe20dcf73502e",
    "Theseus/Library/Unique/Move.lean":"5600b083c106f9f6ab41cdc6010bbe45ffd796a0d8f97845e702ff28a5b69727",
    "Theseus/Library/Unique/Public.lean":"b50086c11c6b84565dd6a7aabc86762030b60fa49e3d9c2e18f7d467c7303618",
    "Theseus/Library/Unique/Asset.lean":"c71ab0b7821ce03380dc78e3ec0eb1324fa504a4a822a04ab75c70f32ad6867a",
    "Theseus/Library/Unique/Contract.lean":"4aa01b8d048f07804aae729d86109f3e16827de15fc97d14902c3312e751f14a",
    "Theseus/Library/Unique/Links.lean":"91387b495a1e93022161b635ddfe471c573e6fc2fa1b72baa36ab4aed2e16f0e",
    "Theseus/Library/Unique/Library.lean":"36d9a314e7adeea8864cba5d1720e43eac218809c885136bfa54eb6c3edd10a1",
    "Theseus/Library/Unique/Client.lean":"e438ef87524b6f00819354b93829d00857535ef951921c143e7db383e58c87d5",
    "Theseus/Library/Unique/ClientEntry.lean":"726d1cfc37a91905cad38b0d44bc57e76f17b9e5af6f4f3b1f83331d1af4a6e7",
    "Theseus/Library/Unique/ProgramA.lean":"6e892a613451b30620f0dee8df1e19b4158fbf7c2d6ebfae6d7b39b8c7044e4d",
    "Theseus/Library/Unique/ProgramB.lean":"f8c4d7a040f2474c0a2d3ee44b10d1c7c15680c6287eaaa5362dea64cda3cae7",
    "examples/library/queue.hpp":"537eaab8599a1e089347ed2a05e762b8a7931bd6d4a2fb8ebdf47a58dfc140d3",
    "examples/library/queue_a.cpp":"7f823257f6be8724e88e3c949dc7204f26d87da14e0160fe94cc3c3d6148795e",
    "examples/library/queue_b.cpp":"5e8003cce00e7f56a0c635a746ad97908b5d5c15fc88a290b396fa6e5ba1e587",
    "examples/library/unique_int.hpp":"80a5479fafddb0107247865809ce341c75d1fde2ca01c2974fd043de2b7c5323",
    "examples/library/unique_a.cpp":"f98d84fb32db0921a3c56baeb2678251109f3209eab6066a3930a07b4ad3cfc2",
    "examples/library/unique_b.cpp":"4f1213e7315092b9a9be476255057bff7d75b258d16efbd689a9ff1c25e19a38",
    "tests/framework/KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/AuditParts.lean":"3f0e8db30ac4bdbf8bde23ac7e8c34742164ed971a6b37b1982ec9aa1e679e74",
}

L="Theseus.Library."
Q,U=L+"Queue.",L+"Unique."
I="Theseus.Logic.Indexed."
F="Theseus.Framework.Refinement"
S="Theseus.Tests.Direction"
INPUT,NEG,AUDIT="DirectionInput DirectionControls DirectionAudit".split()
DIRECT,LAW="indexed","directional"
CODE={site:"tests/framework/views/Refine"+site.capitalize()+".lean" for site in ("queue","unique")}


def library(site):
    return {"queue":Q,"unique":U}[site]


def imports(site):
    clients=["ClientA","ClientB"] if site=="queue" else ["Client","ClientEntry"]
    return [library(site)+m for m in clients]


def header(site,directional):
    text=read(PINS,CODE[site])
    intro=text[:text.index("abbrev StateWithOutput" if site=="queue" else "/-- The key")]
    intro=unique(intro,"namespace Theseus.Tests.Refine"+site.capitalize(),"namespace "+S)
    intro=unique(intro,"/-!", "".join("import "+m+"\n" for m in imports(site))+"\n/-!")
    if not directional:
        intro=unique(intro,"import "+F+"\n","")
        intro=unique(intro,"Framework.Refinement ","")
    return intro


# Directly express the phase and the old/new output facts at the indexed cut.
QUEUE_POP="""def active (s : Queue.Site) (m : Memory) : Prop :=
  ∃ b, m.blocks[s.root]? = some (some b) ∧ b.phase = .live

theorem checkPop (spec : Queue.Pop p V) (outside : s.outside a)
    (hd : gather order stack = ([.ptr s.loc,.loc a],vs)) (ok : Object.Ordinary k)
    (live : V.live s n m) (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ p (.live (.invoke i Queue.popName order :: k) stack m) m
      iprop(V.own s g n γ xs ∗ integer γ a h old) k vs
      (fun e out w => iprop(
        ⌜e = .value (boolean (!xs.isEmpty)) ∧ w = [] ∧ V.live s n out ∧
          Changes m out 1 (Queue.popWrites s a xs) ∧ active s m ∧ active s out⌝ ∗
        V.own s g n γ xs.tail ∗ integer γ a h (Queue.popped xs old))) := by
  refine (spec s g n xs a h old outside γ i k vs m order stack hd ok live room).consequence .rfl ?_
  intro e out w
  unfold Indexed.View.result
  dsimp only [Queue.View.obj,Queue.output]
  iintro ⟨%facts,H⟩
  obtain ⟨ret,events,after,changes⟩ := facts
  isplitr [H]
  · ipureintro
    exact ⟨ret,events,after,changes,V.active live,V.active after⟩
  · iexact H

theorem popRule (spec : Queue.Pop p V) : Queue.Pop p V := by
  intro s g n xs a h old outside γ i k vs m order stack hd ok live room
  have step := checkPop (γ := γ) (g := g) (h := h) (i := i) (xs := xs) (old := old)
    spec outside hd ok live room
  refine step.consequence .rfl ?_
  intro e out w
  unfold Indexed.View.result
  dsimp only [Queue.View.obj,Queue.output]
  iintro ⟨%facts,H⟩
  isplitr [H]
  · ipureintro
    exact ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1⟩
  · iexact H

"""

QUEUE_EXIT="""theorem checkCleanup (spec : Queue.Destroy p V) (live : V.live s n m) :
    Rule γ p (.live (.destroy "" (.loc s.loc) :: k) vs m) m (V.own s g n γ xs) k vs
      (fun e out w => iprop(∃ cells : List Int,
        ⌜e = .fall ∧ w = [] ∧ Queue.Destroyed s m out ∧ cells.length = n ∧
          Range out s.base n ∧ active s m ∧ out.blocks[s.root]? = some none⌝ ∗
        slice γ s.base g cells)) := by
  refine (spec s γ g n xs m k vs live).consequence .rfl ?_
  intro e out w
  iintro ⟨%cells,%facts,H⟩
  obtain ⟨ret,events,dead,len,range⟩ := facts
  iexists cells
  isplitr [H]
  · ipureintro
    exact ⟨ret,events,dead,len,range,V.active live,dead.retired s.root ⟨Nat.le_refl _,Nat.le_add_right ..⟩⟩
  · iexact H

theorem cleanupRule (spec : Queue.Destroy p V) : Queue.Destroy p V := by
  intro s γ g n xs m k vs live
  refine (checkCleanup (γ := γ) (g := g) (xs := xs) (k := k) (vs := vs) spec live).consequence .rfl ?_
  intro e out w
  iintro ⟨%cells,%facts,H⟩
  iexists cells
  isplitr [H]
  · ipureintro
    exact ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2.1⟩
  · iexact H

"""

QUEUE_CALL="""theorem install (link : Header.Linked Queue.library p) : Queue.Spec p Wrapped.view := by
  have raw : Queue.Spec p Wrapped.view := by
    rw [Wrapped.view_eq]
    exact Queue.implementation link
  have rules := linked link
  exact ⟨raw.construct,raw.push,rules.1,raw.size,rules.2⟩

theorem first : VerifiedMain Queue.clientA (· = 0) (fun _ => False) :=
  Queue.ClientA.caller rfl (install Queue.linkA)

theorem second : VerifiedMain Queue.clientB (· = 20) (fun _ => False) :=
  Queue.ClientB.caller rfl (install Queue.linkB)
"""

QUEUE_BAD="""theorem unknownCell :
    ¬ ∀ xs ys : List Int, xs.length = 1 → ys.length = 1 → xs = ys := by
  intro all
  exact (by decide : ([1] : List Int) ≠ [2]) (all [1] [2] rfl rfl)

theorem unclosed :
    slice γ s.base g [old] ∗ integer γ s.base g h' ⊢ False := by
  iintro ⟨S,X⟩
  ihave Y := slice.singleton.1 $$ S
  iapply Indexed.exclusive $$ [$Y $X]
"""


def queue_parts(raw,directional):
    return dict(outputLaw=chunk(raw,"abbrev StateWithOutput","def cleanup ") if directional else QUEUE_POP,
                expiryLaw=chunk(raw,"def cleanup ","/-- The allocation key") if directional else QUEUE_EXIT,
                loanClose=chunk(raw,"theorem reclaim ","theorem noSynthesis "),
                linked=chunk(raw,"theorem linked ","example : Queue.Pop ")+QUEUE_CALL)


def queue_controls(raw,directional):
    code=chunk(raw,"theorem receiverConflict","theorem linked ")
    if directional:
        code=chunk(raw,"theorem noSynthesis ","theorem receiverConflict")+code
    return code+QUEUE_BAD


# Close the same one-cell loan explicitly, using the provider's two-argument wand.
WRITE="""  iintro ⟨W,F⟩
  ihave ⟨H,X,K⟩ := V.borrow γ s j x $$ F
  imod Indexed.write (w := .num y) slot True.intro $$ [$W $X] with ⟨W,Y⟩
  imodintro
  iframe W
  iapply K $$ %y H Y

"""

OBSERVE="""  intro γ m s j x k vs ordinary valid room i order stack hd
  have raw := get γ m s (some j) k vs ordinary valid.1 valid.2 room i order stack hd
  let close : Assertion := iprop(∀ y : Int, V.hold γ s (some j) -∗
      integer γ ⟨j,0⟩ 0 y -∗ V.own γ s (some (j,y)))
  refine (raw.frame (iprop(integer γ ⟨j,0⟩ 0 x ∗ close))).consequence (V.borrow γ s j x) ?_
  intro e out w
  dsimp only [Unique.observed,close]
  iintro ⟨⟨%facts,H⟩,X,K⟩
  obtain ⟨ret,events,live,target,change⟩ := facts
  isplitr [H X K]
  · ipureintro
    exact ⟨ret,events,⟨live,target⟩,change⟩
  · iapply K $$ %x H X

"""

SELF="""theorem checkSelf (spec : SelfAssign p V) (ordinary : Object.Ordinary k)
    (valid : V.valid m s h) (room : m.blocks.size + 1 ≤ 2^31)
    (hd : gather order stack = ([.ptr s.loc,.loc s.loc],vs)) :
    Rule γ p (.live (.invoke i assignName order :: k) stack m) m (V.own γ s h) k vs
      (fun e out w => iprop(⌜e = .value (.loc s.loc) ∧ w = [] ∧ V.valid out s h ∧
        Unique.Post m out 1 (fun _ => False) none ∧
        (∃ b, m.blocks[s.root]? = some (some b) ∧ b.phase = .live) ∧
        (∃ b, out.blocks[s.root]? = some (some b) ∧ b.phase = .live)⌝ ∗ V.own γ s h)) := by
  refine (spec γ m s h k vs ordinary valid room i order stack hd).consequence .rfl ?_
  intro e out w
  unfold unchanged
  iintro ⟨%facts,H⟩
  obtain ⟨ret,events,after,change⟩ := facts
  isplitr [H]
  · ipureintro
    exact ⟨ret,events,after,change,V.active valid.1,V.active after.1⟩
  · iexact H

theorem selfRule (spec : SelfAssign p V) : SelfAssign p V := by
  intro γ m s h k vs ordinary valid room i order stack hd
  refine (checkSelf (γ := γ) (i := i) spec ordinary valid room hd).consequence .rfl ?_
  intro e out w
  unfold unchanged
  iintro ⟨%f,H⟩
  isplitr [H]
  · ipureintro
    exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1⟩
  · iexact H

"""

TRANSFER="""theorem checkTransfer (spec : Assign p V) (ordinary : Object.Ordinary k)
    (dst : V.valid m s h) (src : V.valid m d r) (room : m.blocks.size + 5 ≤ 2^31)
    (hd : gather order stack = ([.ptr s.loc,.loc d.loc],vs)) :
    Rule γ p (.live (.invoke i assignName order :: k) stack m) m
      iprop(V.own γ s h ∗ V.own γ d r) k vs
      (fun e out w => iprop(⌜e = .value (.loc s.loc) ∧ w = [] ∧ V.valid out s r ∧
        V.valid out d none ∧ Unique.Post m out 5 (fun j => j = s.member ∨ j = d.member) (targetOf h) ∧
        s.root ≠ d.root ∧ Apart h r ∧
        ∀ j, targetOf h = some j → out.blocks[j]? = some none⌝ ∗ V.own γ s r ∗ V.own γ d none)) := by
  refine Rule.inspect (separation (V := V) (h := h) (r := r) (s := s) (d := d)) ?_
  rintro ⟨different,apart⟩
  refine (spec γ m s d h r k vs ordinary dst src room i order stack hd).consequence .rfl ?_
  intro e out w
  unfold movedTo
  iintro ⟨%facts,H⟩
  obtain ⟨ret,events,after,other,change⟩ := facts
  isplitr [H]
  · ipureintro
    exact ⟨ret,events,after,other,change,different,apart,change.freed⟩
  · iexact H

theorem transferRule (spec : Assign p V) : Assign p V := by
  intro γ m s d h r k vs ordinary dst src room i order stack hd
  refine (checkTransfer (γ := γ) (i := i) spec ordinary dst src room hd).consequence .rfl ?_
  intro e out w
  unfold movedTo
  iintro ⟨%f,H⟩
  isplitr [H]
  · ipureintro
    exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1⟩
  · iexact H

"""

UNIQUE_CALL="""theorem install (link : Header.Linked library p) : Spec p concrete := by
  have raw := implementation link
  have rules := linked link
  exact ⟨raw.empty,raw.adopt,raw.move,raw.get,raw.release,raw.reset,rules.2.2,rules.2.1,raw.destroy⟩

theorem observe : GetClosed programA concrete := (linked linkA).1

theorem first : VerifiedMain programA (· = 42) (fun _ => False) :=
  Client.callerA entryA (install linkA)

theorem second : VerifiedMain programB (· = 20) (fun _ => False) :=
  Client.callerB entryB (install linkB)
"""

UNIQUE_BAD="""theorem aliasConflict : ¬ Apart (some (j,x)) (some (j,y)) :=
  fun bad => bad j rfl rfl

theorem hidden :
    ¬ ∀ u v : Holding, targetOf u = targetOf v → u = v := by
  intro all
  exact (by decide : (some (1,2) : Holding) ≠ some (1,3)) (all (some (1,2)) (some (1,3)) rfl)
"""

INVALID="""theorem oldHandle
    (gone : Unique.Post m out 5 (fun j => j = s.member ∨ j = d.member) (targetOf h))
    (old : targetOf h = some j) :
    heap γ out ∗ V.own γ s (some (j,x)) ⊢ False := by
  unfold Unique.View.own
  iintro ⟨W,-,A⟩
  iapply asset.stale (x := x) (gone.freed j old) $$ [$W $A]

"""

BAD_CHOICE="""theorem noSynthesis :
    ¬ Nonempty (Operation.Synthesis (fun q : Point => fun u : Holding => targetOf u = q)) := by
  rintro ⟨plan⟩
  apply hidden
  intro u v eq
  exact plan.unique (x := targetOf u) rfl eq.symm
"""


def unique_parts(raw,directional):
    if directional:
        borrow=chunk(raw,"def payload ","/-- Retaining")
        get=chunk(raw,"def GetClosed ","def handleModel ")
        own=chunk(raw,"def handleModel ","def owners ")
        transfer=chunk(raw,"def owners ","theorem invalidated ")
    else:
        borrow=chunk(raw,"theorem writeBack ","  apply (payload V ")+WRITE
        get=chunk(raw,"def GetClosed ","  intro γ m s j x k vs ordinary valid room i order stack hd")+OBSERVE
        own=SELF
        transfer=chunk(raw,"theorem separation ","private theorem retirement")+TRANSFER
    return dict(loanWrite=borrow,loanClose=get,selfAssignment=own,transfer=transfer,
                linked=chunk(raw,"theorem linked ","example : GetClosed ")+UNIQUE_CALL)


def unique_controls(raw,directional):
    closed=chunk(raw,"theorem unclosed ","def GetClosed ")
    if not directional:
        closed=unique(closed,"(payload V γ s j).full x","V.own γ s (some (j,x))")
        closed=unique(closed,"[payload,Unique.View.own,asset]","[Unique.View.own,asset]")
    expiry=chunk(raw,"theorem invalidated ","theorem noSecondOwner ") if directional else INVALID
    return (closed+expiry+chunk(raw,"theorem noSecondOwner ","theorem linked ")+
            UNIQUE_BAD+(("\n"+BAD_CHOICE) if directional else ""))



def names(site,arm):
    # The controls after the measured operation cannot supply any of its laws.
    if site=="unique":
        groups=[["aliasConflict","noSecondOwner"],["hidden"],["unclosed"],["oldHandle"]]
    else:
        groups=[["receiverConflict","sameBuffer"],["unknownCell"],["unclosed"]]
    if arm==LAW:
        groups[1].append("noSynthesis")
    return groups


def negative(site,arm):
    raw=read(PINS,CODE[site])
    intro=header(site,arm==LAW).split("noncomputable section\n",1)[1]
    code=(queue_controls(raw,arm==LAW) if site=="queue" else unique_controls(raw,arm==LAW))
    extra="variable {h' : Int}\n\n" if site=="queue" else ""
    text="import "+INPUT+"\nnoncomputable section\n"+intro+extra+code+"\nend "+S+"\n"
    return text+prints(S+"."+n for group in names(site,arm) for n in group)


class Refine(Reviewed):
    SELF=b.BASE+"b1_refine.py"
    ROW="refine"
    SITES=["queue","unique"]
    ARMS=[DIRECT,LAW]
    POLICY="79293fe76cd68e5b2f8c638a985e045953bb399579fdb06e76f21c177b9cec99"
    MEASURED,AUDIT=INPUT,AUDIT
    PINS=PINS
    EMBEDDED={Q+"Library":["examples/library/queue.hpp"],
              Q+"A":["examples/library/queue_a.cpp","examples/library/queue.hpp"],
              Q+"B":["examples/library/queue_b.cpp","examples/library/queue.hpp"],
              U+"Library":["examples/library/unique_int.hpp"],
              U+"ProgramA":["examples/library/unique_a.cpp","examples/library/unique_int.hpp"],
              U+"ProgramB":["examples/library/unique_b.cpp","examples/library/unique_int.hpp"]}

    def support(self):
        graph={}
        add(graph,F,True)
        add(graph,"Theseus.Framework.Wrapped",True)
        for site in self.SITES:
            lib=library(site)
            for mod in (lib+"Implementation",lib+"Links",*imports(site)):
                add(graph,mod)
        add(graph,PARTS)
        return graph,{}

    def archives(self,site):
        return [CODE[site]]

    def endpoints(self,slot):
        site,arm=slot["case"],slot["arm"]
        selected=S+"."
        if site=="queue":
            view=["Theseus.Framework.Wrapped.view",Q+"View.own"]
            laws=["checkPop","checkCleanup"]
            indexed=["popRule","cleanupRule","reclaim"]
            if arm==LAW:
                laws.append("popPlan")
        else:
            view=[U+"concrete",U+"View.borrow"]
            laws=["separation","checkSelf","checkTransfer"]
            indexed=["getClosed","writeBack","selfRule","transferRule","observe"]
            if arm==LAW:
                laws+=["movePlan","payload"]
        return dict(view=view,law=[selected+n for n in laws],indexed=[selected+n for n in indexed],
                    operation=[selected+n for n in ("linked","install","first","second")])

    def controls(self,slot):
        labels=["inferred-no-alias","nonfunctional-output","unclosed-loan","invalidated-handle"]
        return {"proof:"+k:[S+"."+n for n in group] for k,group in
                zip(labels,names(slot["case"],slot["arm"]))}

    def sections(self,site,arm):
        directional=arm==LAW
        raw=read(PINS,CODE[site])
        parts=(queue_parts if site=="queue" else unique_parts)(raw,directional)
        roots=["popRule","cleanupRule","reclaim"] if site=="queue" else [
            "getClosed","writeBack","selfRule","transferRule","observe"]
        return dict(header=header(site,directional),**parts,
                    reports="\nend "+S+"\n"+prints(S+"."+n for n in roots+["linked","first","second"]))

    def body(self,site,arm):
        return {INPUT:"".join(self.sections(site,arm).values()),NEG:negative(site,arm)}

    def boundary(self,case,site,arm):
        graph=case["graph"]
        same(case["native"],{},"embedded programs")
        need(not set(graph)&{"RefineQueue","RefineUnique",Q+"Link",U+"Link"},"previous results")
        front=b.links.restrict(INPUT,graph,{})["graph"]
        need(not {NEG,AUDIT} & set(front),"negative proof in measured input")
        same(F in graph,arm==LAW,"directional gate")
        same(sorted(set(front)&set(self.EMBEDDED)),
             sorted(m for m in self.EMBEDDED if m.startswith(library(site))),"public targets")

    def evidence(self,site,arm):
        via=arm==LAW
        lib=library(site)
        queue=site=="queue"
        op=F+".Operation."
        q=S+"."
        blocked=["Theseus.Tests.RefineQueue","Theseus.Tests.RefineUnique",lib+"verifiedA",lib+"verifiedB"]
        if not via:
            blocked.append(F)
        common=[lib+"implementation",q+"popRule" if queue else q+"transferRule",
                q+"cleanupRule" if queue else q+"selfRule"]
        if via:
            common.extend([op+"check",op+"Checked.synthesize",op+"Checked.escape",
                           q+("popPlan" if queue else "movePlan")])
        if not queue:
            common.extend([q+"getClosed",q+"separation",U+"View.borrow",U+"asset.apart"])
            if via:
                common.append(F+".Loan.use")
        checks=[[q+"linked",blocked,common]]
        for k,suffix in zip(("first","second"),("A","B")):
            caller="Client"+suffix+".caller" if queue else "Client.caller"+suffix
            checks.append([q+k,blocked,[q+"install",q+"linked",lib+caller,lib+"link"+suffix]])
        if queue:
            checks.extend([
                [q+"popRule",blocked,[q+"checkPop",Q+"View.active",I+"Rule.consequence"]],
                [q+"reclaim",blocked,[q+"cleanupRule",q+"checkCleanup",I+"Rule.frame"]],
                [q+"sameBuffer",blocked,[Q+"View.borrowed"]],
                [q+"receiverConflict",blocked,[Q+"Site.outside"]],
                [q+"unknownCell",blocked,[]],
            ])
        else:
            checks.extend([
                [q+"observe",blocked,[q+"linked",q+"getClosed",U+"linkA"]],
                [q+"writeBack",blocked,[U+"View.borrow",I+"write"]+([F+".Loan.update"] if via else [])],
                [q+"transferRule",blocked,[q+"checkTransfer",I+"Rule.inspect",U+"View.distinct",U+"asset.apart"]],
                [q+"oldHandle",blocked,[U+"asset.stale"]+([q+"invalidated"] if via else [U+"Post.freed"])],
                [q+"aliasConflict",blocked,[U+"Apart"]],
                [q+"noSecondOwner",blocked,[U+"asset.exclusive"]],
                [q+"hidden",blocked,[U+"targetOf"]],
            ])
        checks.append([q+"unclosed",blocked,[I+"exclusive"]])
        if via:
            checks.append([q+"noSynthesis",blocked,[op+"Synthesis"]])
        return checks,[],[[[name],blocked,[]] for name in [INPUT,NEG]]


assign=Refine()
project,sources,produce,check=assign.project,assign.sources,assign.produce,assign.check

"""Matched local composition proofs at the registered public lifetime cuts."""
import re

import b1_projection as b
from b1_projection import ROOT, n, need, same, digest

SELF = b.BASE+"b1_composition_law.py"
TEST = "tests/framework/lifetime/"
INPUT, CTRL, AUDIT = "CompositionInput", "CompositionReject", "CompositionReview"
TYPES, CLIENT, WITNESS = "CompositionGrowthAPI", "CompositionGrowthClient", "CompositionPath"
DIRECT, EXPLICIT, DERIVED = "direct", "explicit-composition", "derived-schedule"
FW, LIB = "Theseus.Framework.", "Theseus.Library."
LC, RET = FW+"LifetimeComposition.", FW+"Retirement."
IC, IL = "GrowthReplay.InteractionCleanup.", "GrowthReplay.InteractionLink."
RC = "BoundaryReplay.Recovery."
CC, NEG = "Composition.", "Composition.Controls."
FAIL = {"failed-child":("child",42), "failed-body":("body",24)}
NATIVE = {
    LIB+"Recovery.Child":["examples/library/member_failure.cpp"],
    LIB+"Recovery.Body":["examples/library/body_failure.cpp"],
    LIB+"Guard.Library":["examples/library/restore.hpp"],
    LIB+"Guard.Recovered":["examples/library/recovered.cpp","examples/library/restore.hpp"],
    LIB+"Mini.Library":["examples/library/mini_vector.hpp"],
    LIB+"Mini.Program":["examples/library/vector.cpp","examples/library/mini_vector.hpp"],
}
TEMPLATES = {
    "failure":"CompositionExamples CompositionMode CompositionWitness CompositionControls CompositionRuns",
    "recover":"BoundaryRecovery BoundaryLink BoundaryControls CompositionControls",
    "growth":"InteractionCleanup InteractionCleanupFill InteractionCleanupRun InteractionClient InteractionLink "
             "GrowthPrefix GrowthActive GrowthCases CompositionControls",
}
PINS = {
    "Theseus/Applications/RecoverWitness.lean": "2839d8c62b8a34f93836bae1b6cd1a891800f9ffcf5452ae5006c577eedac67a",
    "Theseus/Framework/Activation.lean": "940e783fd35fc8c29b0ad9d70dd57ed4c7cff22825b6a8b6d50755025bb13e4a",
    "Theseus/Framework/LifetimeBoundary.lean": "7ba073361975ab6b30626c20f42485df3a8c81016194cdcc054a435c1174f0c7",
    "Theseus/Framework/LifetimeComposition.lean": "6f9eb8deecae5bafff9e2299cd720d7c2f82c06a94b6d366618ff3a93eda6519",
    "Theseus/Framework/LifetimeGrowth.lean": "c2fabfd288fae60e692943c7d3486c318ed37ef6095446dc16e98e372f4297c2",
    "Theseus/Framework/Retirement.lean": "77577a0da096ee0d8c02b2899dbab0f711430975d7412050447ac3d260c0cf27",
    "Theseus/Library/Guard/Library.lean": "cdb1de8d4b2bfa4a52577ce3070e208c160dad96fc3a9cf5b15766048b9e0baf",
    "Theseus/Library/Guard/Recovered.lean": "0dfa520ef8e317020ad3948227be00d38bf6c734fcc85abdc1a8453ea8e6411b",
    "Theseus/Inputs/Mini.lean": "fd2d046816f76333b6af4f4cb9526710ec4430ccf8831df0599edc6050f72ffd",
    "Theseus/Library/Mini/Library.lean": "13af97f556f4fbca4a2d398cd9ce9fb188407881bc9486ff18c84fecbc4a1587",
    "Theseus/Library/Mini/Program.lean": "fd29971e8adfccd69d2023336c077f9fea8a6e8ef7f6728483a47d2787f21615",
    "Theseus/Library/Mini/Witness.lean": "5d213a7346401f31cc03d3643d93602523913c3daba422ba2589c583f0f8716d",
    "Theseus/Library/Recovery/Body.lean": "e41c678849e954fe34329264370a6e7d3eee892d0e6d64d3f3e96e0df6f5fb24",
    "Theseus/Library/Recovery/Child.lean": "33825516528cf5ad7a89fb7496f4e5a0b80761a16ee476c0d6680a3b98aa4b79",
    "Theseus/Logic/GuardIris.lean": "2daea85990de2c62c55fb379b722453f431a0b5f030f1f537a1ddbadc5beeada",
    "examples/library/body_failure.cpp": "fa5154f445981f0ea86e85156220f24566b4f0173f6fea3f4ee7b1348139d998",
    "examples/library/member_failure.cpp": "8fa49d81d6bc09fc5f1e2b30a0f0fdac4ecfece325297b005ba9196b3c35ed58",
    "examples/library/mini_vector.hpp": "6bdb9700f7ca5760cf7d9afcd153eac5f727047cc94675fa39fa048997fac82b",
    "examples/library/recovered.cpp": "8e1fac9c8bb6f57dc10f4f408af4c8e9395c3020f3ad99c91f6df31a1f1d4a13",
    "examples/library/restore.hpp": "bddfde8c298bb0f0e5a000322b3e1e88d04b45dda45c42a4d148902a2eba5601",
    "examples/library/vector.cpp": "4afaa6b6a1f7b351c3bccb99019ccb0b5a30a36d446f56acac49b422ccad61a5",
    "tests/framework/AuditModules.lean": "2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
    "tests/framework/AuditParts.lean": "3f0e8db30ac4bdbf8bde23ac7e8c34742164ed971a6b37b1982ec9aa1e679e74",
    "tests/framework/KernelDeps.lean": "2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/lifetime/BoundaryControls.lean": "676c3f0d97e868ecbf9c14a7b4af1c9573d17d7f0181b8211e46e523ffa1241d",
    "tests/framework/lifetime/BoundaryLink.lean": "2103e7be7a0ccc00d3796f1e2f3eb7a5db0ddd5dc22b3bcae9b998d3a62ab45c",
    "tests/framework/lifetime/BoundaryRecovery.lean": "abb6765a3d385f4ce43c9e3d09e683029aa8b7ade62b4da360e978a18ee9c812",
    "tests/framework/lifetime/CompositionControls.lean": "f72066bef0a34c820cbad245059e2c87b771606b435924ca27d2f11af6162502",
    "tests/framework/lifetime/CompositionExamples.lean": "269c76e1f4e9fde7434199b3f805fb654bbe51c421686557ce367175785761d5",
    "tests/framework/lifetime/CompositionMode.lean": "5fb599e58765f0485daf60a3efe96db1af92ca976aa9147f731438f65732c2c9",
    "tests/framework/lifetime/CompositionRuns.lean": "f4ba2825399cc93e7445061f6fa02eda15a2b4eb4a0426482d2da97b43d42094",
    "tests/framework/lifetime/CompositionWitness.lean": "7a6352906337189ae79937ff6bbbfd1f04702970c28ecf4255b9cc9a968baaa9",
    "tests/framework/lifetime/GrowthActive.lean": "44b880fae7ffda233b472fed6b1d063f2fcf7e0a791cf3339bec0ff820538af7",
    "tests/framework/lifetime/GrowthCases.lean": "210b2cd6389b0ed85653d971e80524510f8d2c55538cc46e7b99c32527e549d6",
    "tests/framework/lifetime/GrowthPrefix.lean": "2b4e2cb30d9c7ffdcb540c41c9069c085c2316262391b4a681e548ad2903ff28",
    "tests/framework/lifetime/InteractionCleanup.lean": "8463b405adc092fd27737a169be063dade2c1820c7769978cc90d52523f0efff",
    "tests/framework/lifetime/InteractionCleanupFill.lean": "8f765919d328412497174a82bce8fcee4cd9d42cec992b2cf8abac28fa2b5ffa",
    "tests/framework/lifetime/InteractionCleanupRun.lean": "084c6b4a5910ec4d36e11d3c386ec47d3bbff0b952dc3bf92d339dbf5e145e43",
    "tests/framework/lifetime/InteractionClient.lean": "cf4afc69beef610d28128d8edcd7b44f66df0c8e4d17d884ba35d8446376f4cd",
    "tests/framework/lifetime/InteractionLink.lean": "ca3b03c329c94a30e3c66568d993141a890a856bb8b67956fa4fea3afb3747a2"
}


def read(path):
    data = (ROOT/path).read_bytes()
    same(b.cov.digest(data),PINS[path],"composition input "+path)
    return data.decode()


def code(mod,*ranges):
    rows = read(TEST+mod+".lean").splitlines(keepends=True)
    need(all(1<=a<=z<=len(rows) for a,z in ranges),"missing reviewed lifetime cut")
    return "".join("".join(rows[a-1:z]) for a,z in ranges)


def replace(text,old,new):
    same(text.count(old),1,"composition anchor "+old)
    return text.replace(old,new)


def imports(*names):
    return "".join("import "+m+"\n" for m in names)+"\n"


def prints(names):
    return "".join("#print axioms "+name+"\n" for name in dict.fromkeys(names))


def flatten(table):
    return list(dict.fromkeys(name for group in table.values() for name in group))


def selected(site):
    if site in FAIL:
        return [LIB+"Recovery."+FAIL[site][0].title()]
    return [name for name in NATIVE if name.startswith(LIB+("Mini." if site=="growth" else "Guard."))]


def paths(site):
    return {p for m in selected(site) for p in NATIVE[m]}


def archives(site):
    key = "failure" if site in FAIL else site
    return {TEST+m+".lean" for m in TEMPLATES[key].split()}


# At a failed registration the local certificate stops immediately after
# retirement. Composition consumes the exact same suspended state on the right.
JOIN = """
open Theseus.Logic Theseus.RollbackTrace Theseus.Framework.Failure

theorem closeLayer {p : Program} {ex : ExceptionObject} {m mid : Memory}
    {a : Addr} {b : Block} {all xs ys : List Ticket} {k : Code} {d : String}
    {vs : Stack} {after : List Ticket → List Addr → State → Prop}
    (broken : Aborted m a b xs)
    (nz : a.block ≠ 0) (debt : all = xs ++ ys) (calls : Sweep p xs m mid)
    (root : mid.blocks[a.block]? = some (some b))
    (next : Release p ex (.live (.propagate ex :: k) vs (mid.finishDestruction (.loc a))) ys
      (fun lost idle => after (⟨a,b.generation,d⟩ :: lost) (dormant m b ++ idle))) :
    Release p ex (.live (.propagate ex :: .drop :: .register d (.loc a) :: k) vs m) all after := by
  subst all
  obtain ⟨lost,idle,t,work,done⟩ := next
  have localRun : Ordered p ex
      (.live (.propagate ex :: .drop :: .register d (.loc a) :: k) vs m)
      (xs ++ []) [⟨a,b.generation,d⟩] (dormant m b ++ [])
      (.live (.propagate ex :: k) vs (mid.finishDestruction (.loc a))) :=
    .abort broken nz calls root .stop
  refine ⟨⟨a,b.generation,d⟩ :: lost,dormant m b ++ idle,t,?_,done⟩
  simpa only [List.append_nil,List.cons_append,List.nil_append] using localRun.join work

"""
LEAVE = """  repeat
    apply Release.leave
    case scan => cpp_ctor_eq
    case quiet => lifetime_eq
"""


def layer(rule,count):
    text = LEAVE+f"""  apply {rule}
  case broken => cpp_pending
  case nz => exact of_decide_eq_true rfl
  case debt => rfl
  case calls =>
"""
    for waiting in reversed(range(count)):
        text += """    apply Sweep.cons
    case head => compose_leaf
    case waiting =>
"""
        text += ("      apply later\n      case head => lifetime_eq\n"*waiting)
        text += "      exact fun _ mem => by cases mem\n"
    return text+"""    exact Sweep.nil
    all_goals lifetime_eq
  case root => lifetime_eq
"""


def failure(site,arm):
    short,answer = FAIL[site]
    child = short=="child"
    selected_header = selected(site)[0]
    source = imports("CompositionMode",selected_header,"Theseus.RunTrace")
    source += code("CompositionExamples",(5,7))
    if arm!=DIRECT:
        source += JOIN
    source += "set_option maxHeartbeats 700000 in\n"
    source += code("CompositionExamples",(10,11) if child else (14,15))
    source += "  refine ⟨_,rfl,?_⟩\n  repeat compose_start\n"
    if arm==DERIVED:
        source += """  repeat
    first
    | (apply Release.leave
       case scan => cpp_ctor_eq
       case quiet => lifetime_eq)
    | (apply closeLayer
       case broken => cpp_pending
       case nz => exact of_decide_eq_true rfl
       case debt => rfl
       case calls => compose_sweep
       case root => lifetime_eq)
"""
    else:
        # The inner Refuse has no completed children. Reset remains
        # owed by Batch at that cut. The body example has one layer.
        rule = "Release.abort" if arm==DIRECT else "closeLayer"
        for count in ([0,1] if child else [2]):
            source += layer(rule,count)
        source += LEAVE
    source += "  compose_caught\nend Composition\n"
    source += code("CompositionRuns",(4,64),(65,66) if child else (68,69))
    source += f"""
theorem {short}Main : Logic.VerifiedMain {short} (· = {answer}) (fun _ => False) :=
  failed{short.title()}.verified.main
end Composition
"""
    witness = code("CompositionWitness",(1,1) if child else (2,2),(3,8),(9,9) if child else (10,11),
                   (13,13) if child else (14,14),(15,30),(31,32) if child else (34,35),(39,40))
    return source,witness


def failed_checks(site):
    short,answer = FAIL[site]
    text = imports(INPUT,WITNESS)
    text += code("CompositionControls",(4,29),*([(40,57)] if short=="child" else [(30,39),(58,61)]))
    if short=="child":
        text += """
theorem wrongHandlerResult : ¬ Certified child ⟨["Reset"],["Refuse","Batch"],40,43⟩ 2 [⟨5,0⟩] := by
  intro proof
  exact (by decide : (42 : Int) ≠ 43) (required proof childRun).2

theorem omitted : ¬ Certified child ⟨[],["Refuse","Batch"],40,42⟩ 2 [⟨5,0⟩] := by
  intro proof
  have bad : [reset.dtor] = [] := (required proof childRun).1
  cases bad
"""
    text += f"""
theorem exactTrace (w : Word) (r : Outcome) :
    Walk {short} .all (initial {short}) w (.final r) ↔ w = {short}Events ∧ r = .normal {answer} := by
  refine ⟨fun path => failed{short.title()}.sameWord path {short}Run,?_⟩
  rintro ⟨rfl,rfl⟩
  exact {short}Run

theorem wrongHistory {{w : Word}} (wrong : w ≠ {short}Events) :
    ¬ Walk {short} .all (initial {short}) w (.final (.normal {answer})) :=
  fun run => wrong ((exactTrace _ _).mp run).1

theorem wrongOrder :
    ¬ Walk {short} .all (initial {short}) {short}Events.reverse (.final (.normal {answer})) :=
  wrongHistory (by decide +kernel)
"""
    return text+"\nend Composition.Controls\n"


# Fragment composition changes the heap at the interior port. Keep the
# pending jobs, the continuation, the outside suffix and the exact arguments.
ROUTE = """
inductive Route (γ : GName) (p : Program) (o : Outside) (k : Code) (vs : Stack) :
    Jobs → Memory → Memory → Assertion → Assertion → Word → Prop where
  | last {m out : Memory} {d : String} {x : Value} {P Q : Assertion} {w : Word}
      (one : Fragment γ p o ⟨.destroy d x :: .expire :: k,vs,.fall,m⟩
        ⟨.expire :: k,vs,.fall,out⟩ P Q w) :
      Route γ p o k vs [(d,x)] m out P Q w
  | quiet {m mid out : Memory} {d : String} {x : Value} {ys : Jobs}
      {P Q R : Assertion} {v : Word}
      (one : Fragment γ p o ⟨.destroy d x :: pendingCode ys k,vs,.fall,m⟩
        ⟨pendingCode ys k,vs,.fall,mid⟩ P Q [])
      (tail : Route γ p o k vs ys mid out Q R v) :
      Route γ p o k vs ((d,x)::ys) m out P R v

theorem Route.replay {γ : GName} {p : Program} {o : Outside} {k : Code} {vs : Stack}
    {xs : Jobs} {m out : Memory} {P Q : Assertion} {w : Word}
    (proof : Route γ p o k vs xs m out P Q w) :
    Fragment γ p o ⟨pendingCode xs k,vs,.fall,m⟩ ⟨.expire :: k,vs,.fall,out⟩ P Q w := by
  induction proof with
  | last one => exact one
  | quiet one _ ih => exact one.bind ih

"""
REC_FIRST = """
theorem privateExit {P : Assertion} {hs : List Activation.Held}
    (ready : P ⊢ point γ x c.generation (n+1) ∗
      Applications.Restoration.guardOwn γ (owed c n a b (n+1) u) n) :
    Fragment γ p (Protect c)
      ⟨.destroy "" (.loc younger) :: .destroy dtor (.loc obj) :: .expire :: k,vs,.fall,
        localBefore c n a b u id⟩
      ⟨.destroy dtor (.loc obj) :: .expire :: k,vs,.fall,owed c n a b (n+1) u⟩
      (Activation.covered γ P (⟨younger,0,n+1⟩ :: hs))
      (Activation.covered γ (store c n a b u γ) hs) [] := by
  have frame : Preserves (localBefore c n a b u id) (owed c n a b (n+1) u) younger := by
    cases u <;> cpp_preserve
  have change := end_point (γ := γ) (g := 0) (n := n+1) (by cases u <;> rfl) frame
  refine Fragment.lift (scalar c n a b u id _ _) ?_ ?_
  · refine ⟨⟨[localScope,params],by cases u <;> rfl⟩,⟨[localScope,params],rfl⟩,?_⟩
    intro j hold
    rcases hold with rfl | rfl <;> cases u <;> rfl
  · change world γ (localBefore c n a b u id) ∗ Activation.covered γ P (⟨younger,0,n+1⟩ :: hs) ⊢
      |==> (world γ (owed c n a b (n+1) u) ∗ Activation.covered γ (store c n a b u γ) hs)
    simp only [Activation.covered,Activation.privateInts,store]
    iintro ⟨W,H,Y,T⟩
    ihave ⟨X,G⟩ := ready $$ H
    imod change $$ [$W $Y] with W
    ihave G := (show Applications.Restoration.guardOwn γ (owed c n a b (n+1) u) n ⊢
      guardOwn γ (owed c n a b (n+1) u) n from .rfl) $$ G
    imodintro
    iframe

include proof in
theorem outerExit {hs : List Activation.Held} :
    Fragment γ p (Protect c)
      ⟨.destroy dtor (.loc obj) :: .expire :: k,vs,.fall,owed c n a b (n+1) u⟩
      ⟨.expire :: k,vs,.fall,destroyed c n a b (n+1) u⟩
      (Activation.covered γ (store c n a b u γ) hs)
      (Activation.covered γ (point γ x c.generation n) hs) [event] := by
  refine Fragment.lift (proof c n a b (n+1) u _ _) ?_ ?_
  · refine ⟨⟨[localScope,params],rfl⟩,⟨[localScope,params],rfl⟩,?_⟩
    intro j hold
    rcases hold with rfl | rfl <;> cases u <;> rfl
  · change world γ (owed c n a b (n+1) u) ∗ Activation.covered γ (store c n a b u γ) hs ⊢
      |==> (world γ (destroyed c n a b (n+1) u) ∗ Activation.covered γ (point γ x c.generation n) hs)
    simp only [Activation.covered,store]
    iintro ⟨W,⟨X,G⟩,T⟩
    imod consume_guard c n a b γ u (n+1) $$ [$W $X $G] with ⟨W,X⟩
    imodintro
    iframe

include proof in
theorem protectedPair {P : Assertion} {hs : List Activation.Held}
    (ready : P ⊢ point γ x c.generation (n+1) ∗
      Applications.Restoration.guardOwn γ (owed c n a b (n+1) u) n) :
    Fragment γ p (Protect c)
      ⟨pendingCode [("",.loc younger),(dtor,.loc obj)] k,vs,.fall,localBefore c n a b u id⟩
      ⟨.expire :: k,vs,.fall,destroyed c n a b (n+1) u⟩
      (Activation.covered γ P (⟨younger,0,n+1⟩ :: hs))
      (Activation.covered γ (point γ x c.generation n) hs) [event] := by
  have left := privateExit (p:=p) (hs:=hs) c n a b u id k vs γ ready
  have right := outerExit (hs:=hs) proof c n a b u k vs γ
"""
REC_JOIN = {
    DIRECT:"""  exact ⟨left.path.trans right.path,left.keep.thenKeep right.keep,left.act.bind right.act⟩
""",
    EXPLICIT:"""  exact left.bind right
""",
    DERIVED:"""  have queue : Route γ p (Protect c) k vs [("",.loc younger),(dtor,.loc obj)]
      (localBefore c n a b u id) (destroyed c n a b (n+1) u)
      (Activation.covered γ P (⟨younger,0,n+1⟩ :: hs))
      (Activation.covered γ (point γ x c.generation n) hs) [event] := by
    repeat' first
      | (apply Route.last; assumption)
      | (apply Route.quiet; assumption)
  exact queue.replay
""",
}


def recover(arm):
    source = code("BoundaryRecovery",(1,4))+code("BoundaryLink",(2,4))
    source += code("BoundaryRecovery",(10,33),(50,52),(144,146))
    if arm==DERIVED:
        source += ROUTE
    source += REC_FIRST+REC_JOIN[arm]
    source += replace(code("BoundaryRecovery",(157,157),(161,170)),
                      "(schedule proof c n a b u id).jobs",'[("",.loc younger),(dtor,.loc obj)]')
    source += """  have pair := protectedPair (hs:=hs) proof c n a b u id
    (pend.code ctx.ret) (pend.values ctx.stack) γ ready
  exact Activation.thenAct pair.act next

end BoundaryReplay.Recovery

"""
    return source+code("BoundaryLink",(6,50),(56,56))


def recover_checks():
    return imports(INPUT,"Theseus.RunTrace","Theseus.Applications.RecoverWitness")+"""
namespace BoundaryReplay.Controls
open Theseus Framework Logic RollbackTrace Library.Guard
"""+code("BoundaryControls",(33,42),(51,54))+"""
theorem wrongHandler : ¬ OutcomeOf recovered (.normal 39) := by
  intro witness
  rcases (recoveredExact _).mp witness with wrong | wrong <;> cases wrong

open Logic.Guard

theorem order (c : Caller) (n a b : Int) (u : Bool) (id : String) :
    (Recovery.localBefore c n a b u id).actions =
      [("",.loc Recovery.younger),(dtor,.loc obj)] := by
  cases u <;> rfl

theorem reversed (c : Caller) (n a b : Int) (u : Bool) (id : String) :
    (Recovery.localBefore c n a b u id).actions ≠
      [(dtor,.loc obj),("",.loc Recovery.younger)] := by
  rw [order]
  intro bad
  exact (by decide : ("" : String) ≠ dtor) (congrArg Prod.fst (List.cons.inj bad).1)

theorem omitted (c : Caller) (n a b : Int) (u : Bool) (id : String) (job : String × Value) :
    (Recovery.localBefore c n a b u id).actions ≠ [job] := by
  rw [order]
  intro bad
  cases bad

end BoundaryReplay.Controls
"""


# Unlike Drain, the last cleanup here can return a store that depends on
# the suspended exception, caller stack and exact remaining continuation.
TRACE = """
inductive Staged (p : Program) (k : Code) (vs : Stack) :
    List (String × Value) → Memory → Memory → Word → Prop where
  | final {d : String} {x : Value} {m out : Memory} {w : Word}
      (path : Segment p (.live (.destroy d x :: k) vs m) (.live k vs out) w) :
      Staged p k vs [(d,x)] m out w
  | silent {d : String} {x : Value} {m mid out : Memory} {w : Word}
      {ys : List (String × Value)}
      (head : To p (.live (.destroy d x :: (ys.map (fun (a,b) => Instr.destroy a b) ++ k)) vs m)
        (.live (ys.map (fun (a,b) => Instr.destroy a b) ++ k) vs mid))
      (tail : Staged p k vs ys mid out w) :
      Staged p k vs ((d,x)::ys) m out w

theorem Staged.path {ys : List (String × Value)} {k : Code} {vs : Stack}
    {m out : Memory} {w : Word} (s : Staged p k vs ys m out w) :
    Segment p (.live (ys.map (fun (a,b) => Instr.destroy a b) ++ k) vs m)
      (.live k vs out) w := by
  induction s with
  | final path => exact path
  | silent head _ ih => exact head.trans ih

theorem Staged.resume {ys : List (String × Value)} {k rest : Code} {vs : Stack}
    {m out : Memory} {w : Word} {ex : ExceptionObject}
    (order : m.actions = ys) (next : nextUnwind ex k = .cleanup [.leave] rest)
    (s : Staged p (.expire :: .propagate ex :: rest) vs ys m out w) :
    Segment p (.live (.propagate ex :: k) vs m)
      (.live (.expire :: .propagate ex :: rest) vs out) w := by
  have live : ys ≠ [] := by
    intro bad
    rw [bad] at s
    cases s
  apply Framework.Retirement.raised order live next
  simpa only [Framework.Retirement.commands,List.append_assoc,List.cons_append,List.nil_append]
    using s.path

"""
GROW_JOIN = """
theorem joined {m mid out : Memory} {k rest : Code} {vs : Stack} {ex : ExceptionObject}
    {d e : String} {x y : Value} {w : Word}
    (order : m.actions = [(d,x),(e,y)])
    (next : nextUnwind ex k = .cleanup [.leave] rest)
    (head : To p (.live (.destroy d x :: .destroy e y :: .expire :: .propagate ex :: rest) vs m)
      (.live (.destroy e y :: .expire :: .propagate ex :: rest) vs mid))
    (tail : Segment p (.live (.destroy e y :: .expire :: .propagate ex :: rest) vs mid)
      (.live (.expire :: .propagate ex :: rest) vs out) w) :
    Segment p (.live (.propagate ex :: k) vs m)
      (.live (.expire :: .propagate ex :: rest) vs out) w := by
"""
GROW_PROOF = {
    DIRECT:"""  refine Segment.trans (v := []) (t := .live (.leave :: .propagate ex :: rest) vs m)
    (Segment.one ?_ rfl) ?_
  · change [(dispatch p (.propagate ex) k vs m).2] = _
    simp [dispatch,next]
  · refine Segment.trans (v := []) (t := .live
      (.destroy d x :: .destroy e y :: .expire :: .propagate ex :: rest) vs m)
      (Segment.one ?_ rfl) (head.trans tail)
    change [State.live (cleanupCode m ++ .propagate ex :: rest) vs m] = _
    simp [cleanupCode,order]
""",
    EXPLICIT:"""  exact Framework.Retirement.raised order (by simp) next (head.trans tail)
""",
    DERIVED:"""  apply Staged.resume order next
  repeat' first
    | (apply Staged.final; assumption)
    | (apply Staged.silent; assumption)
""",
}


def growth(arm):
    types = code("InteractionCleanup",(1,1),(6,32),(50,55),(116,116))
    client = imports("GrowthClient","GrowthProvider",TYPES)+code("InteractionClient",(4,66),(74,74))
    source = imports(CLIENT,"InteractionLoop")+code("InteractionCleanup",(6,9),(31,31))
    if arm==DERIVED:
        source += TRACE
    source += GROW_JOIN+GROW_PROOF[arm]
    source += replace(code("InteractionCleanup",(56,112),(116,116)),
        "Framework.Retirement.raised order (by simp) next (start.trans (cut 0).path)",
        "joined order next start (cut 0).path")
    source += code("InteractionCleanupFill",(3,141),(145,145))
    source += code("InteractionCleanupRun",(8,38),(45,47),(51,60),(65,66),(113,113))
    source += code("InteractionLink",(7,9),(16,18),(26,27),(39,39))
    # Importing the linked client also makes the older Grow implementation visible.
    # Keep the cleanup proof on the Rebuild definitions from the original files.
    source = source.replace("raised,install", "raised,Dynamic.install")
    source = source.replace("Library.Mini Mini.Grow ",
        "Library.Mini\nopen Mini.Grow (arg count count_max count_le desired Input completed_once)\nopen ")
    return {TYPES:types,CLIENT:client,INPUT:source}


def growth_checks():
    return imports(INPUT,"GrowthCases",LIB+"Mini.Witness")+"""
namespace GrowthReplay.InteractionLink
open Theseus Library.Mini

theorem exactAnswer (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨composedCleanupVerified.only,fun eq => eq.symm ▸ witness⟩

theorem wrongHandler : ¬ OutcomeOf program (.normal 41) := by
  intro hit
  have bad := (exactAnswer _).mp hit
  cases bad

theorem reversed {m : Memory} {j root : Nat} {d : String} (apart : j ≠ root)
    (order : m.actions = [("",.loc ⟨j,0⟩),(d,.loc ⟨root,0⟩)]) :
    m.actions ≠ [(d,.loc ⟨root,0⟩),("",.loc ⟨j,0⟩)] := by
  rw [order]
  intro bad
  have eq := congrArg Prod.snd (List.cons.inj bad).1
  cases eq
  exact apart rfl

theorem wrongResume {ex : ExceptionObject} {k rest other : Code}
    (scan : nextUnwind ex k = .cleanup [.leave] rest) (different : rest ≠ other) :
    nextUnwind ex k ≠ .cleanup [.leave] other := by
  rw [scan]
  intro bad
  cases bad
  exact different rfl

end GrowthReplay.InteractionLink
"""+replace(code("InteractionCleanupRun",(8,12),(70,101),(113,113)),
    "len ▸ enough bill", "len ▸ Applications.Rebuild.enough bill")


def roles(site,arm):
    if site in FAIL:
        short = FAIL[site][0]
        law = [LC+"Release.abort"] if arm==DIRECT else [CC+"closeLayer",LC+"Ordered.join"]
        return dict(law=law,cleanup=[CC+"failed"+short.title()],
                    operation=[CC+short+"Result"],link=[CC+short+"Main"],
                    witness=[CC+"Reachable."+short+"Run",NEG+"exactTrace"])
    if site=="growth":
        return dict(law=[IC+"joined"]+([IC+"Staged.resume"] if arm==DERIVED else []),
                    cleanup=[IC+"unwind",IC+"composed"],
                    operation=[IC+"composedCleanup",IC+"composedCleanupSpec"],
                    link=[IL+"composedCleanup",IL+"composedCleanupVerified"],
                    witness=[LIB+"Mini.witness",IL+"exactAnswer"])
    return dict(law=[RC+"protectedPair"]+([RC+"Route.replay"] if arm==DERIVED else []),
                cleanup=[RC+"clean"],operation=[RC+"operation",RC+"provider"],
                link=[RC+"linked",RC+"main",RC+"observed"],
                witness=["Theseus.Applications.Restoration.onThrow",
                         "Theseus.Applications.Restoration.onReturn","BoundaryReplay.Controls.recoveredExact"])


def controls(site):
    if site in FAIL:
        blocked = [[NEG+"wrongOrder"],[NEG+"omitted",NEG+"missingRelease"],
                   [NEG+"wrongHandlerResult"],[NEG+"lostOwner"],[NEG+"wrongHistory"]]
        if site=="failed-body":
            blocked[0].append(NEG+"swapped")
    elif site=="growth":
        blocked = [[IL+"reversed"],[IC+"reject","GrowthReplay.noLostEntry"],
                   [IL+"wrongResume",IL+"wrongHandler"],[NEG+"lostOwner"],["GrowthReplay.noSwappedWord"]]
    else:
        c = "BoundaryReplay.Controls."
        blocked = [[c+"reversed"],[c+"omitted"],[c+"wrongHandler"],[NEG+"lostOwner"],[c+"wrongRecoveryHistory"]]
    labels = "wrong-order missing-release wrong-handler missing-outer-frame wrong-history".split()
    result = {"proof:"+key:proofs for key,proofs in zip(labels,blocked,strict=True)}
    if site=="failed-child":
        result["proof:failed-parent-destructor"] = [NEG+"failedParent"]
        result["proof:unstarted-suffix"] = [NEG+"unstarted",NEG+"wrongRegistration"]
    if site=="growth":
        result["proof:false-strong-guarantee"] = ["GrowthReplay.noStrongBudget"]
    return result


def evidence(site,arm):
    """A required path at the selected operation, separately from the link and witness."""
    ep = roles(site,arm)
    measurement, link, witness = ep["cleanup"][0],ep["link"][0],ep["witness"]
    banned = [NEG[:-1],"Theseus.initial_sound","Theseus.RollbackTrace.record",*witness]
    proof = []
    def check(root,avoid,require):
        proof.append((root,avoid,require))
    if site in FAIL:
        short = FAIL[site][0]
        program = LIB+"Recovery."+short
        target = ep["operation"][0]
        other = LIB+"Recovery."+("body" if short=="child" else "child")
        banned += [other, CC+"Reachable"]
        mechanism = [LC+"Ordered.join",CC+"closeLayer"] if arm==DIRECT else [LC+"Release.abort"]
        check(measurement,banned+mechanism+[LC+"Certified.verified","Theseus.Logic.VerifiedMain"],
              ep["law"]+[program,LC+"Begin.borrow",LC+"Acquire.adopt",LC+"Acquire.fail",LC+"Sweep.cons",
                         LC+"Leaf.explicit",CC+"caught",CC+"keep",CC+"freed",FW+"Boundary.Returned.receive"])
        check(link,banned,[measurement,LC+"Certified.verified",FW+"Failure.Verified.main"])
        check(target,banned,[measurement,LC+"Certified.outcome",LC+"Certified.segment",LC+"Certified.cut",
                             LC+"Ordered.realize",LC+"Fragment.frame",LC+"Retained.preserves"])
        check(witness[0],[other,measurement,link,LC+"Certified"],[program,"Theseus.RollbackTrace.record_sound"])
        check(witness[-1],[other],[measurement,witness[0],LC+"Certified.sameWord"])
    elif site=="growth":
        banned += ["GrowthReplay.execute","GrowthReplay.install","GrowthReplay.InteractionLoop.inferred",
                   "Theseus.Applications.Rebuild.Scan.Frame.dropTemp","Theseus.Applications.Rebuild.unwind",
                   "Theseus.Applications.Rebuild.fill","Theseus.Applications.Rebuild.fail",LIB+"Mini.implementation"]
        rules = ([] if arm==DIRECT else [RET+"raised"])+([IC+"Staged.path",IC+"Staged.resume"] if arm==DERIVED else [])
        missing = ([RET+"raised"] if arm==DIRECT else [])+([IC+"Staged"] if arm!=DERIVED else [])
        check(measurement,banned+missing,ep["law"]+[RET+"Pair.order",LIB+"ScalarExit.destroy"]+rules)
        call = ep["operation"][0]
        require = [measurement,IC+"joined",IC+"fill",IC+"refuseLast",IC+"recover",IC+"run",IC+"composed",
                   "GrowthReplay.retire","GrowthReplay.retirement","GrowthReplay.prefixRun",
                   "GrowthReplay.AtFree.releaseTable","GrowthReplay.InteractionLoop.explicit",
                   FW+"LifetimeGrowth.IndexedCut.bind"]
        check(call,banned,require)
        check(ep["operation"][1],banned,[call,IC+"spec",FW+"LifetimeGrowth.IndexedCut.rule"])
        check(ep["link"][-1],banned,[link,call,"GrowthReplay.InteractionClient.complete",
                                      "GrowthReplay.InteractionClient.install","GrowthReplay.runClient",
                                      LIB+"Mini.Caller.rollbackRule",LIB+"Mini.Caller.reuseRule",*require])
        check(witness[0],["GrowthReplay"],[LIB+"Mini.program",LIB+"Execution.witness"])
        check(witness[-1],[],[ep["link"][-1],witness[0]])
    else:
        ap = "Theseus.Applications.Restoration."
        banned += [ap+"Header.operation","BoundaryReplay.Controls"]
        rules = [] if arm==DIRECT else [LC+"Fragment.bind"]
        missing = ([LC+"Fragment.bind"] if arm==DIRECT else [])+([RC+"Route"] if arm!=DERIVED else [])
        check(measurement,banned+missing,ep["law"]+[RC+"privateExit",RC+"outerExit",RC+"scalar",
                LC+"Retained.thenKeep","Theseus.Logic.Action.bind","Theseus.Logic.Guard.consume_guard"]+rules)
        check(ep["operation"][1],banned,[measurement,RC+"operation",ap+"Header.guardDispose",ap+"Header.build"])
        check(ep["link"][1],banned,[link,RC+"provider",measurement])
        check(ep["link"][2],banned,[link,RC+"provider",ap+"checked"])
        check(witness[0],[RC[:-1]],[LIB+"Guard.recovered","Theseus.initial_sound"])
        check(witness[1],[RC[:-1]],[LIB+"Guard.recovered","Theseus.Applications.Reach.viaFork_sound"])
        check(witness[-1],[],[ep["link"][2],*witness[:-1]])
    return proof


def names(items,prefix="``"):
    return "["+",".join(prefix+item for item in dict.fromkeys(items))+"]"


def marks(site,arm):
    return ["rejected missing composition dependency "+roles(site,arm)["law"][0],
            "checked composition "+site+" "+arm]


def audit(site,arm,modules):
    ep, neg = roles(site,arm), controls(site)
    src = imports(INPUT,*(m for m in modules if m!=INPUT),"tests.framework.AuditParts")+"""namespace CompositionReview
open Lean Theseus.Tests
set_option maxHeartbeats 26000000

private def reject (env : Environment) (root missing : Name) : CoreM Unit := do
  try
    checkPass env [root] [missing] []
  catch ex =>
    unless (← ex.toMessageData.toString).endsWith s!"depends on forbidden {missing}" do throw ex
    logInfo m!"rejected missing composition dependency {missing}"
    return
  throwError "banned law survived"

run_meta do
  let env ← getEnv
"""
    for root,avoid,required in evidence(site,arm):
        src += f'  checkPass env [``{root}] {names(avoid,"`")} {names(required)}\n'
    first = [m for m in modules if m not in (WITNESS,CTRL)]
    last = [m for m in modules if m in (WITNESS,CTRL)]
    if site=="growth":
        last.append("GrowthCases")
    public = flatten({k:v for k,v in ep.items() if k!="witness"})
    isolate = [NEG[:-1],"Theseus.initial_sound","Theseus.RollbackTrace.record",*ep["witness"]]
    src += f'  checkParts env {names(first,"`")} {names(isolate,"`")} {names(public)}\n'
    src += f'  checkParts env {names(last,"`")} [] {names(ep["witness"]+flatten(neg))}\n'
    src += f'  reject env ``{ep["cleanup"][0]} ``{ep["law"][0]}\n'
    src += f'  logInfo "{marks(site,arm)[1]}"\nend CompositionReview\n'
    return src


def project_text(site,arm):
    ep = roles(site,arm)
    if site in FAIL:
        main,witness = failure(site,arm)
        texts = {INPUT:main,WITNESS:witness,CTRL:failed_checks(site)}
    elif site=="recover":
        texts = {INPUT:recover(arm),CTRL:recover_checks()}
    else:
        texts = growth(arm)
        texts[CTRL] = growth_checks()
    texts[CTRL] += """
namespace Composition.Controls
open Theseus Logic Framework RollbackTrace Framework.LifetimeComposition
"""+code("CompositionControls",(62,62),(88,102) if site in FAIL else (88,94))+"end Composition.Controls\n"
    texts[INPUT] += prints(flatten({k:v for k,v in ep.items() if k!="witness"}))
    texts[CTRL] += prints(ep["witness"]+flatten(controls(site)))
    texts[AUDIT] = audit(site,arm,list(texts))
    return texts


def reports(site,arm,case,texts,logs):
    same(list(logs),case["order"],"composition reports")
    return projected(site,arm,texts,{m:logs[m] for m in texts})


def projected(site,arm,texts,logs):
    same(list(logs),list(texts),"projected composition reports")
    checked = {}
    for m,src in texts.items():
        if m==AUDIT:
            continue
        expected = re.findall(r"^#print axioms (\S+)$",src,re.M)
        proofs = []
        for line in logs[m].splitlines():
            r = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
            need(r,"unexpected projection diagnostic in "+m)
            axs = r[2].split(", ") if r[2] else []
            need(set(axs)<={"propext","Classical.choice","Quot.sound"} and len(set(axs))==len(axs),"assumptions")
            proofs.append([r[1],axs])
        same([x[0] for x in proofs],expected,"printed composition roots")
        checked[m] = proofs
    lines = logs[AUDIT].splitlines()
    same(lines[-2:],marks(site,arm),"audit challenge")
    for line in lines[:-2]:
        match = re.fullmatch(r"proof occurrence (.+) in (\S+) also resolves in (\S+)",line)
        need(match and match[2] in (set(texts)-{AUDIT}|({"GrowthCases"} if site=="growth" else set())) and match[2]!=match[3],"unexpected audit output")
    return dict(checked=checked,dependencies=evidence(site,arm),review=lines)


PRIOR = set("CompositionExamples CompositionRuns CompositionWitness CompositionControls CompositionAudit "
            "BoundaryRecovery BoundaryLink BoundaryDeps BoundaryControls InteractionCleanup InteractionCleanupRun "
            "InteractionCleanupFill InteractionClient InteractionLink InteractionAudit GrowthLink GrowthWitness".split())
LATE = {WITNESS,CTRL,AUDIT,"Theseus.Applications.RecoverWitness",LIB+"Mini.Witness","GrowthCases"}


def boundary(site,case):
    active = b.links.restrict(INPUT,case["graph"],case["native"])
    same(active["order"],case["order"][:len(active["order"])],"composition input prefix")
    same(case["native"],{},"pretranslated native units")
    same(sorted(set(case["graph"])&set(NATIVE)),sorted(selected(site)),"selected imports")
    same(sorted(set(active["graph"])&set(NATIVE)),sorted(selected(site)),"positive native roots")
    need(PRIOR.isdisjoint(case["graph"]) and LATE.isdisjoint(active["graph"]),"prior or witness contamination")
    required = {WITNESS} if site in FAIL else {"Theseus.Applications.RecoverWitness"} if site=="recover" else {
        LIB+"Mini.Witness","GrowthCases"}
    need(required<=set(case["order"]),"missing witness or controls")


def scopes(site):
    """Evidence references are not an additive allocation of shared law costs."""
    if site in FAIL:
        refs = [["CompositionMode"],["CompositionMode",INPUT],[FW+"LifetimeComposition",INPUT],
                [INPUT],["CompositionMode",FW+"Boundary"]]
    elif site=="recover":
        refs = [["Theseus.Logic.GuardIris",INPUT],["Theseus.Applications.RecoverLifecycle"],
                [FW+"Activation",INPUT],[FW+"LifetimeComposition",INPUT],["Theseus.Applications.RecoverOpen",INPUT]]
    else:
        refs = [["GrowthPrefix","GrowthActive"],["InteractionLoop",INPUT],["GrowthActive",FW+"Retirement",INPUT],
                [INPUT,TYPES],["GrowthClient",INPUT]]
    return dict(zip("leaf-effects adoption retirement hand-cuts handler-laws".split(),refs,strict=True))


def sliced(site,arm,text):
    """Disjoint portions of the active generated source. Keep all surrounding work."""
    if site in FAIL:
        marks = [("provider","theorem closeLayer")]*int(arm!=DIRECT)+[
            ("acquisition","set_option maxHeartbeats 700000 in"),
            ("retirement","  repeat compose_start\n",True),
            ("handler","  compose_caught"),("client","namespace Theseus.Framework.LifetimeComposition")]
    elif site=="growth":
        marks = [("provider","inductive Staged" if arm==DERIVED else "theorem joined"),
                 ("retirement","theorem unwind"),("handler","theorem recover"),
                 ("operation","theorem run "),("client","namespace GrowthReplay.InteractionLink")]
    else:
        marks = [("provider","inductive Route")]*int(arm==DERIVED)+[
            ("leaf","theorem privateExit"),("retirement","theorem protectedPair"),
            ("handler","theorem clean"),("operation","theorem operation"),("client","theorem linked")]
    marks += [("assumptions","#print axioms ")]
    bounds = [("support",0)]
    for name,needle,*after in marks:
        if name!="assumptions":
            same(text.count(needle),1,"charge boundary "+needle)
        pos = text.index(needle)+(len(needle) if after else 0)
        need(pos>bounds[-1][1],"composition source intervals")
        bounds.append((name,pos))
    parts = {}
    for (name,lo),(_,hi) in zip(bounds,bounds[1:]+[(None,len(text))],strict=True):
        parts[name] = dict(startByte=len(text[:lo].encode()),endByte=len(text[:hi].encode()),
                           tokens=n.lex(text[lo:hi],".lean"))
    same(sum(p["tokens"] for p in parts.values()),n.lex(text,".lean"),"composition token partition")
    return parts


class Composition(b.Adapter):
    ROW, SELF = "composition-law", SELF
    POLICY = "df28e9b831225f5e0b7eea8a5d9dcd084df42da532081d3f943d261264dad4a5"
    MEASURED, AUDIT = INPUT,AUDIT
    SITES, ARMS = [*FAIL,"growth","recover"],[DIRECT,EXPLICIT,DERIVED]

    def support(self):
        graph,native = b.support("composition","growth-combinations","growth","boundaries")
        for mod in [LIB+"Mini.Witness","Theseus.Applications.RecoverWitness","Theseus.Applications.BranchWitness"]:
            graph[mod] = dict(graph[mod],compile=True)
        return graph,native

    def endpoints(self,slot):
        return roles(slot["case"],slot["arm"])

    def controls(self,slot):
        return controls(slot["case"])

    def design(self,folder,slot,deps):
        site = slot["case"]
        texts = project_text(site,slot["arm"])
        case = b.graph(folder,texts,deps,AUDIT)
        boundary(site,case)
        return texts,case

    def inputs(self,case,slot,texts):
        site = slot["case"]
        files = paths(site)|archives(site)
        for m in selected(site):
            path = case["graph"][m]["path"]
            stamped = re.findall(r"^-- (\S+) SHA256 ([0-9a-f]{64})$",read(path),re.M)
            same([row for row in stamped if row[0]!="Declarations"],
                 [("Source" if site in FAIL else f,PINS[f]) for f in NATIVE[m]],"native root "+m)
        files.update(spec["path"] for spec in case["graph"].values() if spec["path"] in PINS)
        for f in files:
            same(digest(ROOT/f),PINS[f],"lifetime source "+f)
        return files

    def reports(self,case,slot,texts,logs):
        return reports(slot["case"],slot["arm"],case,texts,logs)

    def prices(self,case,slot,texts,raw):
        site = slot["case"]
        bill = b.partition(case,texts,INPUT,raw,archives(site),paths(site))
        units = scopes(site)
        need(all(m in case["graph"] for xs in units.values() for m in xs),"unpriced composition scope")
        bill["scopes"] = units
        bill["withinApplication"] = sliced(site,slot["arm"],texts[INPUT])
        return bill


assign = Composition()
project, sources, produce, check = assign.project, assign.sources, assign.produce, assign.check

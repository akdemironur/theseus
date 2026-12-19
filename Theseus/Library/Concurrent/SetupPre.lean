import Theseus.Library.Concurrent.Setup

/-! Launch the caller through its four actual declaration statements.
Only the public contract for the borrowed FIFO supplies the constructor
segment and its simultaneous resource transition. -/
noncomputable section
namespace Theseus.Library.Concurrent.Setup
open Logic Logic.Indexed Iris Iris.BI
open Theseus.Library.Queue
local bi (IProp CppGF)

namespace Config
variable (cfg : Config)

def extra (m : Memory) : Automatic.Site :=
  ⟨cfg.other,m.blocks,cfg.fresh.scheduled,[{}]⟩

def attach (m : Memory) := (cfg.extra m).install ((cfg.extra m).liveInt 123)

def last (k : Code) :=
  Instr.exec (Automatic.Site.localInt cfg.other (cfg.d.loc cfg.otherRow 15) 123) :: k

def middle (k : Code) :=
  Instr.exec (cfg.d.construct cfg.n cfg.queueRow) :: cfg.last k

end Config

variable {p : Program} {cfg : Config} {V : View} {m : Memory} {γ : GName} {k : Code}

theorem extra_before (built : Constructed cfg.fresh m) :
    (cfg.extra m).before = m := by
  cases m
  have eq := built.scopes
  dsimp at eq
  rw [eq]
  rfl

theorem extra_old (cfg : Config) (m : Memory) :
    ∀ j, j < m.blocks.size → (cfg.attach m).blocks[j]? = m.blocks[j]? := by
  intro j bound
  simp [Config.attach,Config.extra,Automatic.Site.install,Array.getElem?_push,Nat.ne_of_lt bound]

theorem attach_cost (built : Constructed cfg.fresh m) : (cfg.attach m).blocks.size = cfg.cost := by
  have size : m.blocks.size = 11 := built.size
  simp [Config.attach,Config.extra,Automatic.Site.install,size,Config.cost]

theorem attach_scope (built : Constructed cfg.fresh m) : (cfg.attach m).scopes = [cfg.scope,{}] := by
  have size : m.blocks.size = 11 := built.size
  simp only [Config.attach,Config.extra,Automatic.Site.install,Automatic.Site.addr,size]
  rfl

theorem attach_covers (valid : Valid cfg) (built : Constructed cfg.fresh m) :
    Covers cfg (cfg.attach m) := by
  have size : m.blocks.size = 11 := built.size
  have earlier := Client.Layout.lastContext built valid.distinct valid.first
  intro j b present
  by_cases prior : j < m.blocks.size
  · rw [extra_old cfg m _ prior] at present
    rcases earlier.covers _ _ present with inside | ⟨which,simple⟩
    · exact .inl inside
    · exact .inr ⟨which.imp_right Or.inl,simple⟩
  · have bound := (Array.getElem?_eq_some_iff.mp present).choose
    rw [attach_cost built] at bound
    change j < 12 at bound
    have eq : j = m.blocks.size := by omega
    subst j
    have current := (cfg.extra m).present ((cfg.extra m).liveInt 123)
    cases Option.some.inj (Option.some.inj (present.symm.trans current))
    exact .inr ⟨.inr (.inr size),⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem attached (valid : Valid cfg) (built : Constructed cfg.fresh m)
    (live : V.live cfg.site cfg.n m) : Ctx cfg V (cfg.attach m) := by
  have listing := attach_scope built
  refine ⟨valid,V.extend live (extra_old cfg m) rfl,listing,?_,?_,?_,?_,attach_covers valid built⟩
  · simp [Memory.lookup,listing,Config.scope,List.lookup,Pure.pure,Except.pure,
      show (cfg.d.queue == cfg.other) = false by simp [Ne.symm valid.different.1]]
  · simp [Memory.lookup,listing,Config.scope,List.lookup,Pure.pure,Except.pure,
      show (cfg.d.out == cfg.other) = false by simp [Ne.symm valid.different.2.1],
      show (cfg.d.out == cfg.d.queue) = false by simp [Ne.symm valid.distinct.vars]]
  · simp [Memory.lookup,listing,Config.scope,Pure.pure,Except.pure]
  · intro t
    cases t <;> simp [Site.outside,Config.site,Config.out]

theorem firstTwo (valid : Valid cfg) :
    To p (.live (cfg.decls.map Instr.exec ++ k) [] ({} : Memory).enter)
      (.live (cfg.middle k) [] cfg.fresh.before) := by
  have bound := valid.limit
  have data := Automatic.Site.declareZeros (s:=cfg.d.dataSite) (p:=p)
    (loc:=cfg.d.loc cfg.dataRow 17) Nat.one_ne_zero (by change 1 < 2^31; decide)
    (by omega) valid.pos (.exec (cfg.d.scalar cfg.outRow 123) :: cfg.middle k) []
  have early := Automatic.Site.declareInt (s:=cfg.d.early cfg.n) (p:=p)
    (loc:=cfg.d.loc cfg.outRow 13) (z:=123) (by change 2 ≠ 0; decide)
    (by change 2 < 2^31; decide) (by unfold Fits; decide) (cfg.middle k) []
  exact data.trans early

theorem finalDecl (built : Constructed cfg.fresh m) :
    To p (.live (cfg.last k) [] m) (.live k [] (cfg.attach m)) := by
  have size : (cfg.extra m).blocks.size = 11 := built.size
  have done := Automatic.Site.declareInt (s:=cfg.extra m) (p:=p)
    (loc:=cfg.d.loc cfg.otherRow 15) (z:=123) (by omega) (by omega) (by unfold Fits; decide) k []
  rw [extra_before built] at done
  exact done

theorem constructor (spec : CertifiedSpec p V) (valid : Valid cfg) :
    Certified γ p (.live (cfg.middle k) [] cfg.fresh.before) cfg.fresh.before
      (slice γ cfg.site.base 0 (List.replicate cfg.n 0)) (cfg.last k) []
      (fun e out ev => iprop(⌜e = .fall ∧ ev = [] ∧ Constructed cfg.fresh out ∧
        V.live cfg.site cfg.n out⌝ ∗ V.own cfg.site 0 cfg.n γ [])) := by
  have prior := Client.Layout.priorLast (n:=cfg.n) (old:=123) valid.distinct
  have run := spec.construct cfg.fresh γ 0 (List.replicate cfg.n 0)
    ⟨ty,.prvalue,cfg.d.loc cfg.queueRow 12⟩ (cfg.d.dataArg cfg.n cfg.queueRow)
    (Client.lit (cfg.d.loc cfg.queueRow 20) cfg.n) (cfg.last k) [] rfl
  rw [List.length_replicate] at run
  have limit := valid.limit
  exact run (prior.argument valid.pos) (Client.evalLiteral (by unfold Fits; omega))
    prior.range valid.pos limit (by change 3 + 8 ≤ 2^31; decide)

def Earlier (cfg : Config) (γ : GName) : Assertion :=
  iprop(integer γ (cfg.out false) 0 123 ∗ owner γ cfg.site.base.block .auto .int cfg.n ∗
    owner γ (cfg.out false).block .auto .int 1)

theorem issue : world γ {} ⊢ |==> (heap γ cfg.fresh.before ∗
    slice γ cfg.site.base 0 (List.replicate cfg.n 0) ∗ Earlier cfg γ) := by
  have begin : heap γ {} ⊢ heap γ cfg.d.dataSite.before :=
    heap.transport (fun _ _ h => h) rfl
  refine BIBase.Entails.trans (BIBase.Entails.trans of_scalar begin) ?_
  have initial : heap γ cfg.d.dataSite.before ⊢ |==>
      (heap γ (cfg.d.early cfg.n).before ∗ owner γ cfg.site.base.block .auto .int cfg.n ∗
       slice γ cfg.site.base 0 (List.replicate cfg.n 0)) :=
    Automatic.Site.zeroIssue (s:=cfg.d.dataSite) (γ:=γ) (n:=cfg.n) Nat.one_ne_zero rfl
  have second : heap γ (cfg.d.early cfg.n).before ⊢ |==>
      (heap γ cfg.fresh.before ∗ owner γ (cfg.out false).block .auto .int 1 ∗
       slice γ (cfg.out false) 0 [123]) :=
    Automatic.Site.intIssue (s:=cfg.d.early cfg.n) (γ:=γ) (z:=123) (by change 2 ≠ 0; decide) rfl
  simp only [slice] at second
  unfold Earlier
  iintro W
  imod initial $$ W with ⟨W,A,X⟩
  imod second $$ W with ⟨W,O,Y,-⟩
  imodintro
  iframe

theorem lastIssue (built : Constructed cfg.fresh m) : heap γ m ⊢ |==>
    (heap γ (cfg.attach m) ∗ owner γ (cfg.out true).block .auto .int 1 ∗
      integer γ (cfg.out true) 0 123) := by
  have size : (cfg.extra m).blocks.size = 11 := built.size
  have last := Automatic.Site.intIssue (s:=cfg.extra m) (γ:=γ) (z:=123) (by omega) rfl
  simp only [extra_before built,Automatic.Site.addr,slice,size] at last
  change heap γ m ⊢ |==> (heap γ (cfg.attach m) ∗ owner γ 11 .auto .int 1 ∗ integer γ ⟨11,0⟩ 0 123)
  unfold Config.attach
  iintro W
  imod last $$ W with ⟨W,O,X,-⟩
  imodintro
  iframe

theorem pre (spec : CertifiedSpec p V) (valid : Valid cfg) (k : Code) (γ : GName) :
    world γ {} ⊢ |==> (∃ m : Memory,
      ⌜To p (.live (cfg.decls.map Instr.exec ++ k) [] ({} : Memory).enter) (.live k [] m) ∧
        Ctx cfg V m ∧ m.blocks.size = cfg.cost⌝ ∗
      heap γ m ∗ V.own cfg.site 0 cfg.n γ [] ∗
      integer γ (cfg.out false) 0 123 ∗ integer γ (cfg.out true) 0 123 ∗ Frame cfg γ) := by
  have init := issue (γ:=γ) (cfg:=cfg)
  have run := (constructor (γ:=γ) (k:=k) spec valid).segment (F:=Earlier cfg γ)
  unfold Frame
  unfold Earlier at init run
  iintro W
  imod init $$ W with H
  imod run $$ H with ⟨%e,%out,%ev,%path,W,⟨%facts,Q⟩,X,A,O⟩
  obtain ⟨rfl,rfl,built,live⟩ := facts
  simp only [resume] at path
  imod lastIssue built $$ W with ⟨W,P,Y⟩
  imodintro
  iexists cfg.attach out
  iframe
  ipureintro
  exact ⟨(firstTwo valid).trans (path.trans (finalDecl built)),attached valid built live,
    attach_cost built⟩

end Theseus.Library.Concurrent.Setup

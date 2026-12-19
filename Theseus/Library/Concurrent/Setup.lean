import Theseus.Library.Queue.ClientSites

/-! Client-side setup for two concurrent borrowers of one bounded FIFO.
The initial array, both output objects and the queue stay in main's
scope across both workers. The concrete queue layout remains private. -/
noncomputable section
namespace Theseus.Library.Concurrent.Setup
open Logic Logic.Indexed Iris Iris.BI
open Theseus.Library.Queue
local bi (IProp CppGF)

structure Config where
  d : Client.Layout
  other : String
  dataRow : Nat
  outRow : Nat
  queueRow : Nat
  otherRow : Nat
  row : Nat
  n : Nat

namespace Config
variable (cfg : Config)

def decls : List Stmt :=
  [Automatic.Site.zeros cfg.d.data (cfg.d.loc cfg.dataRow 17) cfg.n,
   cfg.d.scalar cfg.outRow 123,
   cfg.d.construct cfg.n cfg.queueRow,
   Automatic.Site.localInt cfg.other (cfg.d.loc cfg.otherRow 15) 123]

def fresh := cfg.d.createLast cfg.n 123

def site : Site := ⟨cfg.d.queue,3,⟨1,0⟩⟩

def out (_cfg : Config) (tid : Bool) : Addr := ⟨if tid then 11 else 2,0⟩

def cost (_cfg : Config) : Nat := 12

def scope : Scope :=
  { names := [(cfg.other,cfg.out true),(cfg.d.queue,cfg.site.loc),
              (cfg.d.out,cfg.out false),(cfg.d.data,cfg.site.base)],
    owned := [11,3,2,1], exits := [("",.loc cfg.site.loc)] }

def finish : Code := Client.rest [.ret (some (cfg.d.result (.size cfg.row)))]

end Config

structure Valid (cfg : Config) : Prop where
  first : cfg.d.outFirst = true
  distinct : Client.Distinct cfg.d
  different : cfg.other ≠ cfg.d.queue ∧ cfg.other ≠ cfg.d.out ∧ cfg.other ≠ cfg.d.data
  pos : 0 < cfg.n
  limit : cfg.n ≤ 2^30

def parallel : Config :=
  ⟨⟨"d18","d19","d20",fun line col => s!"examples/library/parallel.cpp:{line}:{col}",true⟩,
    "d21",37,38,39,40,45,1⟩

theorem parallel_valid : Valid parallel :=
  ⟨rfl,⟨by decide,by decide,by decide⟩,by decide,by decide,by decide⟩

def Frame (cfg : Config) (γ : GName) : Assertion :=
  iprop(owner γ cfg.site.base.block .auto .int cfg.n ∗
    owner γ (cfg.out false).block .auto .int 1 ∗ owner γ (cfg.out true).block .auto .int 1)

def Covers (cfg : Config) (m : Memory) :=
  ∀ (k : Nat) b, m.blocks[k]? = some (some b) →
    cfg.site.ownsBlock k ∨ ((k = 1 ∨ k = 2 ∨ k = 11) ∧ Client.Simple b)

structure Ctx (cfg : Config) (V : View) (m : Memory) : Prop where
  valid : Valid cfg
  live : V.live cfg.site cfg.n m
  scopes : m.scopes = [cfg.scope,{}]
  receiver : m.lookup cfg.d.queue = .ok (.loc cfg.site.loc)
  output : m.lookup cfg.d.out = .ok (.loc (cfg.out false))
  other : m.lookup cfg.other = .ok (.loc (cfg.out true))
  outside : ∀ t, cfg.site.outside (cfg.out t)
  covers : Covers cfg m

variable {cfg : Config} {m out : Memory} {V : View} {d : Nat} {W : Nat → Prop}

theorem Ctx.runtime (ctx : Ctx cfg V m) : m.constantFloor = none :=
  (V.range ctx.live).runtime

theorem Ctx.after (ctx : Ctx cfg V m) (step : Changes m out d W)
    (live : V.live cfg.site cfg.n out) : Ctx cfg V out := by
  refine ⟨ctx.valid,live,step.scopes.trans ctx.scopes,?_,?_,?_,ctx.outside,?_⟩
  · simpa [Memory.lookup,step.scopes] using ctx.receiver
  · simpa [Memory.lookup,step.scopes] using ctx.output
  · simpa [Memory.lookup,step.scopes] using ctx.other
  intro k c hc
  by_cases old : k < m.blocks.size
  · have hv : m.blocks[k]? = some m.blocks[k] := Array.getElem?_eq_some_iff.mpr ⟨old,rfl⟩
    cases eq : m.blocks[k] with
    | none => rw [eq] at hv; simp [step.dead k hv] at hc
    | some b =>
      rw [eq] at hv
      obtain ⟨cells,eq⟩ := step.shape k b hv
      cases Option.some.inj (Option.some.inj (hc.symm.trans eq))
      exact ctx.covers k b hv
  · have lt := (Array.getElem?_eq_some_iff.mp hc).choose
    simp [step.retired k (Nat.le_of_not_lt old) lt] at hc

end Theseus.Library.Concurrent.Setup

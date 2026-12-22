import Observers
import BindingRead

/-! Validate the local getter implementation through its actual function
    and field reads. The search policy is a supplied, ordered input.
    Its correspondence with the current elaborator is checked separately. -/
namespace GetterPlan
open Theseus Theseus.Framework Theseus.Framework.Revalidate
open Theseus.Logic Theseus.Logic.Indexed Theseus.Library Observers

structure Source where
  program : Program
  data : Getter
  absent : String
  goal : Program → String → Prop

def alpha : Source := ⟨Pair.a,a,OwnerDestroy.dtorB.key,GoalA⟩
def beta : Source := ⟨Pair.b,b,Accumulator.getDef.key,GoalB⟩

def task (s : Source) : Task :=
  ⟨`Version.ReadVC,[0],[(0,.read),(0,.restore)],[s.data.owner],[.value],1⟩

def candidate (s : Source) (provider : Lean.Name) (priority : Nat) : Candidate :=
  ⟨provider,task s,priority,1⟩

def baseline (s : Source) : Revalidate.Policy := ⟨[candidate s `Version.fallback 100],[],4⟩

/-- Class-specific finalization is a conservative read. The getter never
    calls the destructor, but a different cleanup implementation invalidates
    the enclosing lifetime plan. A trivial destructor has no call key. -/
def lifetime (s : Source) : Plan :=
  match s.data.record.dtor with
  | some key => .call key
  | none => .site s.data.call.key 2 []

def trace (s : Source) : Plan :=
  .both (.call s.data.call.key)
    (.both (.layout s.data.owner)
      (.both (.call s.absent)
        (.both (.search (task s))
          (.both (.site s.data.call.key 2 [0,0,0]) (lifetime s)))))

def env (p : Program) (f : Param) (cfg : Revalidate.Policy) : World Param :=
  ⟨p,cfg,f,[some (f.id,f.ty)]⟩

def old (s : Source) := env s.program s.data.member (baseline s)
def receipt (s : Source) : Plan.Receipt Param (trace s) :=
  ⟨s.data.member,(old s).substitution,(trace s).capture (old s),(trace s).resolve (old s)⟩

structure Delivered (s : Source) (call : Binding.Read) (rows : List Record)
    (absent : Binding.Read) (picked : Option Candidate) : Prop where
  key : call = s.data.call
  owner : rows = [s.data.record]
  missing : absent.functions = []
  chosen : picked = some (candidate s `Version.fallback 100)
  apply : ∀ {p : Program} (d : Definition p) (f : Framework.Member p),
    Selected s.data d f → s.goal p d.key

def law (s : Source) : Plan.Law Param (trace s) where
  premise f := f = s.data.member
  result _ answers := Delivered s answers.1 answers.2.1 answers.2.2.1 answers.2.2.2.1

theorem settled (p : Program) (f : Param) (cfg : Revalidate.Policy) :
    (env p f cfg).Settled := by
  intro value h
  simp [env] at h
  rw [h]
  exact nofun

theorem sourceA : Plan.Checked (law alpha) (old alpha) (receipt alpha) := by
  refine ⟨settled _ _ _,rfl,rfl,rfl,rfl,⟨trivial,rfl,trivial,rfl,rfl,rfl⟩,?_⟩
  intro _
  refine Delivered.mk rfl rfl rfl rfl ?_
  intro p d f sel m site n support _
  exact lift (valid := Accumulator.Ready m site n) (fun γ => support.read)
    (fun ready => sel.observe ready.direct rfl (loadA ready))
    (fun ready => ready.direct.runtime) (preserveA support)

theorem sourceB : Plan.Checked (law beta) (old beta) (receipt beta) := by
  refine ⟨settled _ _ _,rfl,rfl,rfl,rfl,⟨trivial,rfl,trivial,rfl,rfl,trivial⟩,?_⟩
  intro _
  refine Delivered.mk rfl rfl rfl rfl ?_
  intro p d f sel m site h support
  exact lift (valid := OwnerDestroy.Ready m site (Unique.targetOf h)) (fun γ => support.read)
    (fun ready => sel.observe (directB ready) rfl (loadB ready))
    (fun ready => ready.field.runtime) (preserveB support)

variable {s : Source} {p : Program} {cfg : Revalidate.Policy}

theorem carry (stored : Plan.Checked (law s) (old s) (receipt s))
    (d : Definition p) (f : Framework.Member p)
    (now : Plan.Matches (env p f.field cfg) (receipt s))
    (key : d.key = s.data.call.key) (owner : f.layout.owner = s.data.owner) (slot : f.slot = 0) :
    s.goal p d.key ∧
    (Binding.read p s.absent).functions = [] ∧
    cfg.choose (task s) = some (candidate s `Version.fallback 100) := by
  have field : f.field = s.data.member := now.binds
  obtain ⟨eq,_,result⟩ := stored.use now field
  rw [← eq] at result
  have got : Delivered s (Binding.read p s.data.call.key)
      (p.records.filter (·.name == s.data.owner)) (Binding.read p s.absent) (cfg.choose (task s)) := result
  have holds : Binding.Holds p s.data.call := by
    exact ⟨congrArg Binding.Read.functions got.key, congrArg Binding.Read.constant got.key⟩
  have body := d.found
  rw [key,holds.first,s.data.one] at body
  have layout := f.layout.found
  rw [owner,← List.head?_filter,got.owner] at layout
  have chosen : Selected s.data d f :=
    ⟨key,(Option.some.inj body).symm,holds,owner,(Option.some.inj layout).symm,got.owner,slot,field⟩
  exact ⟨got.apply d f chosen,got.missing,got.chosen⟩

theorem stalePolicy {f : Param} (changed : cfg ≠ baseline s) :
    ¬ Plan.Matches (env p f cfg) (receipt s) := by
  intro h
  exact changed (congrArg (fun r : (trace s).Inputs => r.2.2.2.1) h.reads)

theorem staleBody {f : Param}
    (changed : Binding.read p s.data.call.key ≠ Binding.read s.program s.data.call.key) :
    ¬ Plan.Matches (env p f cfg) (receipt s) := by
  intro h
  exact changed (congrArg (fun r : (trace s).Inputs => r.1) h.reads)

theorem staleLifetime {f : Param}
    (changed : (lifetime s).capture (env p f cfg) ≠ (lifetime s).capture (old s)) :
    ¬ Plan.Matches (env p f cfg) (receipt s) := by
  intro h
  exact changed (congrArg (fun r : (trace s).Inputs => r.2.2.2.2.2) h.reads)

theorem staleAbsent {f : Param}
    (changed : (Binding.read p s.absent).functions ≠ (Binding.read s.program s.absent).functions) :
    ¬ Plan.Matches (env p f cfg) (receipt s) := by
  intro h
  exact changed (congrArg (fun r : (trace s).Inputs => r.2.2.1.functions) h.reads)

#print axioms sourceA
#print axioms sourceB
#print axioms carry
#print axioms stalePolicy
#print axioms staleBody
#print axioms staleLifetime
#print axioms staleAbsent
end GetterPlan

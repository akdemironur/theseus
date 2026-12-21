import AB
import Compare
import Theseus.Framework.Revalidate
import Theseus.Logic.Rules

/-! Local replay controls on the two fixed edits. The additional bad programs
are in-memory dependency mutations. The native A, AB, B and edited inputs are
unchanged. The policy tests exercise the bounded rule table only. -/
namespace Pair.Rejection
open Theseus Theseus.Framework Theseus.Framework.Revalidate Theseus.Logic Pair.Edits
open Theseus.Framework.Revalidate.Plan

structure Local where
  names : List (String × Addr)
  held : List (Addr × Access)
  generation : Nat
  phase : Phase
  exits : List Exit
  charge : Nat
  deriving DecidableEq

def keyAddr : Addr := ⟨1,0⟩
def other : Addr := ⟨2,0⟩
def keyCtx : Local := ⟨[("d8",keyAddr)],[(keyAddr,.read)],0,.live,[.fall],0⟩
def resetCtx : Local := ⟨[("d4",keyAddr)],[(keyAddr,.consume)],0,.live,[.value],7⟩

/-- One scope per binding, innermost first. Shadowing preserves the outer
binding and every block. -/
def localMemory (q : Local) : Memory :=
  let cell : Block :=
    {storage := .auto,ty := some .int,size := 1,cells := ∅,
     generation := q.generation,phase := q.phase,fill := .num 1}
  {blocks := #[none,some cell,some cell],scopes := q.names.map (fun x => {names := [x]})}

def snapshot (w : World Local) (p : Plan) : Receipt Local p :=
  ⟨w.args,w.substitution,p.capture w,p.resolve w⟩

private theorem fixed (id : String) (ty : Ty) :
    ∀ x ∈ [some (id,ty)], x ≠ none := by simp

/-- The selected comparison has a cast around the right-hand key. -/
def rhs (f : Option Focus) := f.bind (fun x => x.node.atPath [1,0])

theorem directKey {m : Memory} {i : Info} {p : Program}
    (found : m.lookup "d8" = .ok (.loc keyAddr)) :
    Eval p (.var i "d8") m (.loc keyAddr) m := Eval.var found

theorem explicitKey {m : Memory} {i : Info} {p : Program}
    (found : m.lookup "d8" = .ok (.loc keyAddr)) :
    Eval p (.var i "d8") m (.loc keyAddr) m := by
  intro k vs
  exact directKey found k vs

def wanted : Revalidate.Task := ⟨``Eval,[0],[(0,.read)],[],[.fall],0⟩
def original : Candidate := ⟨``Eval.var,wanted,8,2⟩
def peer : Candidate := ⟨``directKey,wanted,8,2⟩
def preferred : Candidate := ⟨``explicitKey,wanted,9,2⟩
def unrelated : Candidate := ⟨``Exec.skip,{wanted with mode := ``Exec},10,0⟩
def rules : Revalidate.Policy := ⟨[unrelated,original,peer],[],4⟩
def decisionSite : Plan := .site oldCount.key 9 [1,1,0,0]
def decisionPlan : Plan := .both decisionSite (.search wanted)
def countWorld (p : Program) : World Local :=
  ⟨p,rules,keyCtx,[some ("d8",.int)]⟩
def saved := snapshot (countWorld a) decisionPlan
def now := countWorld editA

def readLaw : Law Local decisionPlan where
  premise q := (localMemory q).lookup "d8" = .ok (.loc keyAddr)
  result q answer := answer.2 = some original ∧ ∃ e, rhs answer.1 = some (.expr e) ∧
    ∀ p, Eval p e (localMemory q) (.loc keyAddr) (localMemory q)

theorem prior : Checked readLaw (countWorld a) saved := by
  refine ⟨fixed _ _,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,?_⟩
  intro found
  refine ⟨rfl,.var ⟨.int,.lvalue,"examples/deterministic/count.hpp:22:16"⟩ "d8",rfl,?_⟩
  exact fun _ => Eval.var found

theorem accepted : Matches now saved := ⟨fixed _ _,rfl,rfl,rfl⟩

theorem keyRead : readLaw.result now.args (decisionPlan.resolve now) :=
  (prior.reconstruct accepted rfl).2.2

private theorem changedRule (cfg : Revalidate.Policy) (x : Option Candidate)
    (choice : cfg.choose wanted = x) (different : x ≠ some original) :
    ¬ Matches {now with policy := cfg} saved := by
  apply prior.invalidate
  intro same
  exact different (choice.symm.trans (congrArg Prod.snd same))

def added := {rules with rules := rules.rules ++ [preferred]}
def reversed := {rules with rules := [unrelated,peer,original]}
def cheaper := {peer with cost := 1}
def repriced := {rules with rules := [unrelated,original,cheaper]}
def disabled := {rules with disabled := [original.law]}
def cutoff := {rules with fuel := 1}

theorem policyChanges :
    rules.choose wanted = some original ∧
    original ∈ added.rules ∧ added.choose wanted = some preferred ∧
    reversed.choose wanted = some peer ∧ repriced.choose wanted = some cheaper ∧
    disabled.choose wanted = some peer ∧
    cutoff.choose wanted = none ∧
    (¬ Matches {now with policy := added} saved) ∧
    (¬ Matches {now with policy := reversed} saved) ∧
    (¬ Matches {now with policy := repriced} saved) ∧
    (¬ Matches {now with policy := disabled} saved) ∧
    (¬ Matches {now with policy := cutoff} saved) :=
  ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl,
    changedRule added (some preferred) rfl (by decide),
    changedRule reversed (some peer) rfl (by decide),
    changedRule repriced (some cheaper) rfl (by decide),
    changedRule disabled (some peer) rfl (by decide),
    changedRule cutoff none rfl (by decide)⟩

/-- Equal winners alone cannot validate an ordered table read. -/
theorem conservative :
    ({rules with fuel := 3} : Revalidate.Policy).choose wanted = some original ∧
    ¬ Matches {now with policy := {rules with fuel := 3}} saved := by
  refine ⟨rfl,?_⟩
  intro h
  have bad := congrArg (fun x : Option Focus × Revalidate.Policy => x.2.fuel) h.reads
  change 3 = 4 at bad
  cases bad

def hole := {now with substitution := [none]}
def rebound := {hole with substitution := [some ("d9",.int)]}
def shadow := {keyCtx with names := ("d8",other) :: keyCtx.names}

theorem substitutions :
    (¬ Matches hole saved) ∧
    Matches {hole with substitution := [some ("d8",.int)]} saved ∧
    rebound.Settled ∧ (¬ Matches rebound saved) ∧
    (localMemory keyCtx).lookup "d8" = .ok (.loc keyAddr) ∧
    (localMemory shadow).lookup "d8" = .ok (.loc other) ∧
    (¬ readLaw.premise shadow) ∧ (¬ Matches {now with args := shadow} saved) := by
  refine ⟨fun h => h.fixed (List.mem_singleton_self _),accepted,fixed _ _,?_,rfl,rfl,?_,?_⟩
  · exact fun h => (by decide : [some ("d9",Ty.int)] ≠ [some ("d8",Ty.int)]) h.subst
  · intro h
    change Except.ok (ε := Fault) (Value.loc other) = .ok (.loc keyAddr) at h
    cases h
  · exact fun h => (by decide : shadow ≠ keyCtx) h.binds

/-- A concrete missing key in A becomes a singleton when B is included.
The selected site still agrees, so dropping a negative read would be unsound. -/
def absence : Plan := .both decisionSite (.call dropB.key)
def beforeJoin := snapshot (countWorld a) absence
theorem negativeLookup :
    Matches (countWorld ab) saved ∧
    (Binding.read a dropB.key).functions = [] ∧
    (Binding.read ab dropB.key).functions.length = 1 ∧
    ¬ Matches (countWorld ab) beforeJoin := by
  refine ⟨⟨fixed _ _,rfl,rfl,rfl⟩,rfl,rfl,?_⟩
  intro h
  have bad := congrArg (fun x : Option Focus × Binding.Read => x.2.functions.length) h.reads
  change 1 = 0 at bad
  cases bad

def dup := {editA with funcs := editA.funcs ++ [oldCount.fn]}

theorem ambiguous :
    dup.funcs[9]? = some newCount.fn ∧
    focus dup oldCount.key 9 [1,1,0,0] = none ∧
    ¬ Matches (countWorld dup) saved := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  have bad := congrArg (fun x : Option Focus × Revalidate.Policy => x.1.isSome) h.reads
  change false = true at bad
  cases bad

def resetWorld (p : Program) : World Local :=
  ⟨p,rules,resetCtx,[some ("d4",.record "OwnerCell")]⟩
def emptySite : Plan := .site oldReset.key 4 [0,0,1]
def ctor := cpp_select% (select b_declarations (.constructor "OwnerCell")
  (some "void (int *) noexcept"))
def cleanPlan : Plan := .both emptySite
  (.both (.layout "OwnerCell") (.both (.call ctor.key) (.call dropB.key)))
def cleanup := snapshot (resetWorld b) cleanPlan
def current := resetWorld editB
theorem cleanupMatches : Matches current cleanup := ⟨fixed _ _,rfl,rfl,rfl⟩

def noDelete := {dropB.fn with body := Stmt.skip}
def leaky := {editB with funcs := editB.funcs.set 1 noDelete}
def modified : Definition leaky := ⟨dropB.key,noDelete,rfl⟩

theorem destructorChange :
    modified.signature = dropB.signature ∧ modified.key = dropB.key ∧
    modified.fn.body ≠ dropB.fn.body ∧
    Matches (resetWorld leaky) (snapshot (resetWorld b) emptySite) ∧
    ¬ Matches (resetWorld leaky) cleanup := by
  refine ⟨rfl,rfl,?_,⟨fixed _ _,rfl,rfl,rfl⟩,?_⟩
  · intro h
    cases h
  · intro h
    have bad := congrArg (fun x : Option Focus × List Record × Binding.Read × Binding.Read =>
      x.2.2.2.functions.head?.map Func.body) h.reads
    change some Stmt.skip = some dropB.fn.body at bad
    cases bad

private theorem changedContext (q : Local) (diff : q ≠ resetCtx) :
    ¬ Matches {current with args := q} cleanup := fun h => diff h.binds

theorem contextChanges :
    (¬ Matches {current with args := {resetCtx with held := [(keyAddr,.read)]}} cleanup) ∧
    (¬ Matches {current with args := {resetCtx with generation := 1}} cleanup) ∧
    (¬ Matches {current with args := {resetCtx with phase := .ended}} cleanup) ∧
    (¬ Matches {current with args := {resetCtx with exits := [.exception]}} cleanup) ∧
    (¬ Matches {current with args := {resetCtx with charge := 6}} cleanup) :=
  ⟨changedContext _ (by decide),changedContext _ (by decide),changedContext _ (by decide),
    changedContext _ (by decide),changedContext _ (by decide)⟩

def hitSite : Plan := .site oldCount.key 9 [1,1,0,1,0,0]
def deleteSite : Plan := .site oldReset.key 4 [0,1]
def oldShape : Option Focus → Bool
  | some ⟨_,_,_,.expr (.unary ..)⟩ | some ⟨_,_,_,.stmt (.eval ..)⟩ => true
  | _ => false

theorem siblings :
    oldShape (hitSite.resolve (countWorld a)) = true ∧
    oldShape (hitSite.resolve now) = false ∧
    oldShape (deleteSite.resolve (resetWorld b)) = true ∧
    oldShape (deleteSite.resolve current) = false ∧
    (¬ Matches now (snapshot (countWorld a) hitSite)) ∧
    (¬ Matches current (snapshot (resetWorld b) deleteSite)) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · intro h
    have bad : false = true := congrArg oldShape h.reads
    cases bad
  · intro h
    have bad : false = true := congrArg oldShape h.reads
    cases bad

#print axioms prior
#print axioms accepted
#print axioms keyRead
#print axioms policyChanges
#print axioms conservative
#print axioms substitutions
#print axioms negativeLookup
#print axioms ambiguous
#print axioms cleanupMatches
#print axioms destructorChange
#print axioms contextChanges
#print axioms siblings
end Pair.Rejection

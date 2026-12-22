import EndpointCase
import Theseus.Library.Reverse.ClientCleanup

/-! A terminating continuation reads the rejoined slice through the original
output reference after queue destruction, then retires the entire array. -/
noncomputable section
namespace Theseus.Tests.QueueEndpoint.Sample
open Library Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
variable {p : Program} {V : Queue.View} {γ : GName} {k : Code} {out : Memory}

def exitCode : Code :=
  List.replicate 13 .drop ++ [.exec (.ret (some (names.read 1 1))),.leave,.endCall "main" .int]

theorem discard (vs : Stack) :
    To p (.live (List.replicate vs.length .drop ++ k) vs out) (.live k [] out) := by
  induction vs with
  | nil => exact .refl
  | cons v vs ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append]
    exact To.step rfl rfl ih

theorem survives (change : Changes (parent localScope) out 21 (· = site.addr.block)) :
    Reverse.Client.Footprint out [site.addr.block] := by
  refine ⟨⟨storageScope.names,change.scopes⟩,?_⟩
  intro j b h
  by_cases old : j < (parent localScope).blocks.size
  · have here : j = site.addr.block := by
      change j < 2 at old
      change j = 1
      by_cases zero : j = 0
      · subst j
        have gone := change.dead 0 rfl
        simp [gone] at h
      omega
    subst j
    obtain ⟨cells,eq⟩ := change.shape site.addr.block (Automatic.Site.active 4 ∅) rfl
    cases Option.some.inj (Option.some.inj (h.symm.trans eq))
    exact ⟨List.mem_singleton.mpr rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have bound := (Array.getElem?_eq_some_iff.mp h).choose
    simp [change.retired j (Nat.le_of_not_lt old) bound] at h

def desired := results (· = 9) (fun _ => False)

theorem close {data : List Int} (len : data.length = 2)
    (change : Changes (parent localScope) out 21 (· = site.addr.block)) :
    heap γ out ∗ supply localScope γ 0 .auto 4 data 9 [0] ⊢
      wp p (.live exitCode (readings []) out) [] desired := by
  have ref : out.lookup names.out = .ok (.loc (advance localScope.base 2)) := by
    rw [Memory.lookup,change.scopes]
    rfl
  have whereNine : (data ++ [9,0])[2]? = some (9:Int) := by
    rw [List.getElem?_append_right (by omega),len]
    rfl
  have actions : out.actions = [] := by
    simp [Memory.actions,change.scopes,parent,localScope,storageScope,Memory.interleaveExits]
  have expire : To p (.live [.jump .ret,.leave,.endCall "main" .int] [.num 9] out)
      (.live [.jump .ret,.endCall "main" .int] [.num 9] out.leave) :=
    Arguments.jumpScope actions
  let objs : Reverse.Client.Objects := [(site.addr.block,data ++ [9,0])]
  have cleanup := Reverse.Client.cleanup (m := out) (γ := γ) (objects := objs) (survives change)
  have arr : supply localScope γ 0 .auto 4 data 9 [0] ⊢ Reverse.Client.issued γ objs := by
    have total : (data ++ [9,0]).length = 4 := by simp [len]
    simp only [supply,objs,Reverse.Client.issued,total]
    rw [show localScope.base = ⟨site.addr.block,0⟩ from rfl]
    iintro ⟨X,O⟩
    iframe
  have skip := discard (p := p) (out := out) (readings [])
    (k := [.exec (.ret (some (names.read 1 1))),.leave,.endCall "main" .int])
  apply skip.wp
  have endScope : heap γ out ∗ supply localScope γ 0 .auto 4 data 9 [0] ⊢
      wp p (.live [.jump .ret,.leave,.endCall "main" .int] [.num 9] out) [] desired := by
    apply expire.wp
    refine BIBase.Entails.trans ?_ wp_update
    iintro ⟨W,A⟩
    ihave H := arr $$ A
    imod cleanup $$ [$W $H] with ⟨W,%clean⟩
    imodintro
    have none : out.leave.actions = [] := by
      simp [Memory.actions,clean.2,Memory.interleaveExits]
    iapply (Arguments.mainReturn none).wp (wp_end ?_) $$ W
    iintro _
    unfold desired results
    ipureintro
    rfl
  unfold supply at endScope ⊢
  iintro ⟨W,A,O⟩
  ihave %slot := slice.lookup whereNine $$ [$W $A]
  obtain ⟨b,atOutput⟩ := slot
  have reading : Eval p (names.read 1 1) out (.num 9) out :=
    Queue.Client.evalOutput ref atOutput
  iapply (Arguments.ret reading).wp endScope $$ [$W $A $O]

theorem observed (use : Contract p V) :
    world γ site.before ⊢ wp p (.live (runCode p V exitCode) [] localScope.before) [] desired := by
  have ok : Object.Ordinary exitCode := fun _ _ => rfl
  have replay := checked (γ := γ) (vs := []) use ok
  refine BIBase.Entails.trans ?_ wp_update
  iintro W
  imod issue $$ W with ⟨W,H⟩
  imodintro
  have done : heap γ localScope.before ∗ input γ ⊢
      wp p (.live (runCode p V exitCode) [] localScope.before) [] desired := by
    refine replay.use ?_
    intro e out ev
    unfold result
    iintro ⟨W,%data,%facts,A⟩
    obtain ⟨rfl,rfl,len,change,_⟩ := facts
    simp only [resume,List.append_nil]
    iapply close len change $$ [$W $A]
  unfold input at done
  iapply done $$ [$W $H]

end Theseus.Tests.QueueEndpoint.Sample

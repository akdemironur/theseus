import Theseus.Framework.OrderedRefMode
import Theseus.Applications.AttemptAt

/-! An application-specific adapter from the Guard model to the generic
initializer rule. Parameter order is reconstructed by the framework.
Only the contract knows the result memory and the observation. -/
noncomputable section
namespace Theseus.Applications.Restoration
open Logic Logic.Guard Framework Framework.Resumption Iris Iris.BI
local bi (IProp CppGF)

def client (id cnt dst : String) (z : Int) : Caller :=
  { id, generation := 0, left := some (integer z cnt),
    right := some { reserved with localDecl := dst },
    inner := {names := [(dst,addr 3)], owned := [3]},
    outer := {names := [(cnt,addr 2),(id,x)], owned := [2,1]}, root := {} }

variable {p : Program} {i : Info} {id cnt dst : String} {k : Code} {vs : Stack}
  {n y : Int} {m : Memory} {φ : Condition}

def pendingInit (i : Info) (dst : String) (k : Code) : Code :=
  .initLocal i ⟨dst,.int,false⟩ (addr 3) :: k

def livePair (m : Memory) (n z : Int) (P : Prop) : Prop :=
  ∀ u v, HasInt m x u n → HasInt m (addr 2) v z → P

@[cpp_initializer] theorem applyAttempt (api : AttemptAt p)
    (layout : m = (client id cnt dst (y+1+1)).mem n)
    (safe : escapesCleanup ex (pendingInit i dst k) = false)
    (fits : Fits n) (room : n < 2147483647) (lo : Fits y) (hi : Fits (y+1))
    (returned : livePair (normal (client id cnt dst (y+1+1)) n) n (y+1+1)
      (Complete p (Logic.resume (pendingInit i dst k) vs (.value (.num (n+1)))
        (normal (client id cnt dst (y+1+1)) n)) [event] φ))
    (raised : livePair (thrown (client id cnt dst (y+1+1)) n) n (y+1+1)
      ((thrown (client id cnt dst (y+1+1)) n).load ex.loc = .ok (.num (n+1)) →
        Complete p (Logic.resume (pendingInit i dst k) vs (.raised ex)
          (thrown (client id cnt dst (y+1+1)) n)) [event] φ)) :
    Dispatch p fn i (.initLocal i ⟨dst,.int,false⟩ (addr 3) :: k) vs
      id cnt x (addr 2) 0 0 n y m φ := by
  subst m
  let c := client id cnt dst (y+1+1)
  intro γ order args a b choices actual
  obtain ⟨ha,hb⟩ : Fits a ∧ Fits b := by
    rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨lo,hi⟩
    · exact ⟨hi,lo⟩
  have call := api γ i order args (pendingInit i dst k) vs c n a b actual safe fits room ha hb
  apply Triple.use (call_frame call (point γ (addr 2) 0 (y+1+1)))
  intro exit out w
  simp only [List.nil_append]
  unfold attemptPost
  iintro ⟨W,⟨%post,X⟩,I⟩
  obtain ⟨rfl,post⟩ := post
  split at post
  · obtain ⟨rfl,rfl,load⟩ := post
    iapply (recover (γ := γ) (g := c.generation) (h := 0)
      (fun u v hx hc => raised u v hx hc load)) $$ [$W $X $I]
  · obtain ⟨rfl,rfl⟩ := post
    iapply (recover (γ := γ) (g := c.generation) (h := 0) returned) $$ [$W $X $I]

end Theseus.Applications.Restoration

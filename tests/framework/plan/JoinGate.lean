import Theseus.Framework.Join
import Theseus.Framework.Automatic.Gate

/-! The two permitted orders of a pointer comparison call the observer
    with different stacks. They can join only after the corresponding
    binary instruction has consumed both values. The common tail still
    has to execute the short-circuit test and the promised right arm. -/
noncomputable section
namespace GateJoin
open Theseus Framework Framework.Automatic Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {L : Ledger α} {p : Program} {m : Memory} {rest : List Scope}
  {xs ys zs : List α} {n cost d : Nat} {i h : Info} {e f r : Expr}
  {γ : GName} {vs : Stack} {k : Code} {v w z : Value} {b stop : Bool}

def site (L : Ledger α) (γ : GName) (ys : List α) (rest : List Scope) (n cost : Nat)
    (k : Code) (vs : Stack) (b : Bool) : Join.Site where
  code := k
  stack := vs
  exit := .value (boolean b)
  data := fun _ => Unit
  cost := fun _ _ => cost
  events := fun _ _ => []
  valid := fun _ _ => Frame L ys rest (n+cost)
  own := fun _ _ => L.resources γ ys

/-- The call may change the store and ledger. Its continuation includes
    precisely the unexecuted operations of the selected order. -/
theorem observe (tag : Bool) (before : Frame L xs rest n m)
    (read : Automatic.Expression L p xs n e v ys cost)
    {K : Code} {stack : Stack} (ord : Object.Ordinary K)
    (suffix : ∀ out, Frame L ys rest (n+cost) out →
      To p (.live K (v :: stack) out) (.live k (boolean b :: vs) out)) :
    Join.Edge (site L γ ys rest n cost k vs b) tag γ p
      (.live (.eval e :: K) stack m) m (L.resources γ xs) := by
  intro hist Φ R next
  apply read γ K stack before ord hist Φ R
  intro exit out word
  unfold result
  iintro ⟨W,⟨%facts,A⟩,F⟩
  obtain ⟨rfl,rfl,after⟩ := facts
  have done := next (.value (boolean b)) out []
  simp only [site,resume,List.append_nil] at done ⊢
  iapply (suffix out after).wp done
  unfold Join.Site.arm
  iframe W F
  iexists ()
  iframe A
  ipureintro
  exact ⟨rfl,rfl,after.size.trans (by rw [before.size]),after⟩

def choose (stop : Bool) (h : Info) (f : Expr) :=
  if stop then Instr.choose h [.push (.num 1)] [.eval f]
  else Instr.choose h [.eval f] [.push (.num 0)]

theorem tail (right : Right L p ys (n+cost) stop f b z zs d) (ordinary : Object.Ordinary k) :
    Join.Tail (site L γ ys rest n cost (choose stop h f :: k) vs b)
      γ p m k vs (result L zs rest (n+(cost+d)) γ (.value z)) := by
  intro tag _ out _ after
  change Frame L ys rest (n+cost) out at after
  simp only [site,resume,List.nil_append,← Nat.add_assoc]
  cases right with
  | short =>
    have skipped : To p (.live (choose b h f :: k) (boolean b :: vs) out)
        (.live k (boolean b :: vs) out) := by
      cases b <;> exact To.step rfl rfl (Segment.one rfl rfl)
    refine Rule.lift (exit:=.value (boolean b)) (out:=out) skipped ?_
    unfold result
    iintro ⟨W,A⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,after⟩
  | more read =>
    have take : To p (.live (choose stop h f :: k) (boolean (!stop) :: vs) out)
        (.live (.eval f :: k) vs out) := by
      cases stop <;> exact Segment.one rfl rfl
    intro hist Φ R next
    exact take.wp (read γ k vs after ordinary hist Φ R next)


theorem gate (stop : Bool)
    (read : Automatic.Expression L p xs n e v ys cost)
    (null : ∀ m, Eval p r m w m)
    (orders : incoming p i "!=" e r = both i "!=" e r)
    (operation : compute L p ys (n+cost) i "!=" v w (boolean b))
    (right : Right L p ys (n+cost) stop f b z zs d) :
    Automatic.Expression L p xs n
      (.binary h (if stop then "||" else "&&") (.binary i "!=" e r) f) z zs (cost+d) := by
  intro m rest γ k vs before ordinary
  let K := choose stop h f :: k
  have ord : Object.Ordinary K := by cases stop <;> exact fun _ _ => ordinary _ _
  have start : To p (.live (.eval (.binary h (if stop then "||" else "&&")
        (.binary i "!=" e r) f) :: k) vs m)
      (.live (.eval (.binary i "!=" e r) :: K) vs m) := by
    cases stop <;> exact Segment.one rfl rfl
  have bothOrders := congrFun (congrFun (congrFun orders m) K) vs
  unfold incoming both at bothOrders
  have shared := tail (γ:=γ) (m:=m) (rest:=rest) (vs:=vs) (h:=h) right ordinary
  have joined : Rule γ p (.live (.eval (.binary i "!=" e r) :: K) vs m)
      m (L.resources γ xs) k vs (result L zs rest (n+(cost+d)) γ (.value z)) := by
    refine Join.fork bothOrders rfl rfl ?_ ?_ shared
    · exact observe false before read (fun _ _ => ord _ _)
        (fun out after => (null out _ _).trans (operation after K vs false))
    · intro hist Φ R next
      apply To.wp (null m _ _)
      exact observe (K:=.binary i "!=" true :: K) (stack:=w :: vs)
        (b:=b) (k:=K) (vs:=vs) (γ:=γ) true before read (fun _ _ => ord _ _)
        (fun _ after => operation after K vs true) hist Φ R next
  intro hist Φ R next
  exact start.wp (joined hist Φ R next)

end GateJoin

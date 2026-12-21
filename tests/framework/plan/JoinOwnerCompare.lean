import JoinOwner
import Theseus.Framework.Normalize

noncomputable section
namespace GateJoin
open Theseus Library.Unique Framework Framework.Automatic Logic Logic.Indexed Iris Iris.BI Campaign
local bi (IProp CppGF)

variable {α : Type} {L : Ledger α} {p : Program} {m : Memory} {rest : List Scope}
  {xs ys zs : List α} {n cost d : Nat} {i h : Info} {e f r : Expr}
  {γ : GName} {vs : Stack} {k : Code} {v w z : Value} {b stop : Bool}

theorem namedTail (right : Right L p ys (n+cost) stop f b z zs d)
    (after : Frame L ys rest (n+cost) m) (ord : Object.Ordinary k) :
    Rule γ p (.live (choose stop h f :: k) (boolean b :: vs) m) m
      (L.resources γ ys) k vs (result L zs rest (n+(cost+d)) γ (.value z)) := by
  rw [← Nat.add_assoc]
  cases right with
  | short =>
    have skip : To p (.live (choose b h f :: k) (boolean b :: vs) m)
        (.live k (boolean b :: vs) m) := by
      cases b <;> exact To.step rfl rfl (Segment.one rfl rfl)
    refine Rule.lift (exit:=.value (boolean b)) (out:=m) skip ?_
    unfold result
    iintro ⟨W,A⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,after⟩
  | more read =>
    have take : To p (.live (choose stop h f :: k) (boolean (!stop) :: vs) m)
        (.live (.eval f :: k) vs m) := by
      cases stop <;> exact Segment.one rfl rfl
    intro hist Φ R next
    exact take.wp (read γ k vs after ord hist Φ R next)

theorem namedGate (stop : Bool)
    (read : Automatic.Expression L p xs n e v ys cost)
    (null : ∀ m, Eval p r m w m)
    (orders : incoming p i "!=" e r = both i "!=" e r)
    (operation : compute L p ys (n+cost) i "!=" v w (boolean b))
    (right : Right L p ys (n+cost) stop f b z zs d) :
    Automatic.Expression L p xs n
      (.binary h (if stop then "||" else "&&") (.binary i "!=" e r) f) z zs (cost+d) := by
  intro m rest γ k vs before ordinary hist Φ R next
  let K := choose stop h f :: k
  have ord : Object.Ordinary K := by cases stop <;> exact fun _ _ => ordinary _ _
  have start : To p (.live (.eval (.binary h (if stop then "||" else "&&")
        (.binary i "!=" e r) f) :: k) vs m)
      (.live (.eval (.binary i "!=" e r) :: K) vs m) := by
    cases stop <;> exact Segment.one rfl rfl
  apply start.wp
  apply read.binary null orders operation γ K vs before ord hist Φ R
  intro exit out word
  unfold result
  iintro ⟨W,⟨%facts,A⟩,F⟩
  obtain ⟨rfl,rfl,after⟩ := facts
  simp only [K,resume,List.append_nil]
  iapply namedTail (h:=h) (vs:=vs) (γ:=γ) right after ordinary hist Φ R next $$ [$W $A $F]

theorem named {V : View} (owners : Spec program V) : Complete program 27 := by
  cpp_automatic_start
  repeat' first | apply namedGate false | apply namedGate true | cpp_automatic_step

theorem normalized {V : View} (owners : Spec program V) : Complete program 27 := by
  cpp_share_terms => cpp_client

end GateJoin

import Theseus.Framework.MutableCall
import Theseus.Logic.CheckedBatch
import Theseus.Run

/-! A concrete, permitted call can disprove a postcondition. Issue the
    input slice at the actual call memory and follow one machine execution
    through the ordinary higher-order expression contract. -/
noncomputable section
namespace Theseus.Framework.Buffer.Mutable.Concrete
open Logic Logic.Indexed Iris Iris.BI
local stepindex Nat
local bi (IProp CppGF)

def grants (a : Addr) (g : Nat) : List Int → Batch
  | [] => []
  | x :: xs => (cellKey a, .cell g .int .live (.num x)) :: grants (advance a 1) g xs

theorem grants_slice (γ : GName) (a : Addr) (g : Nat) (xs : List Int) :
    tickets γ (grants a g xs) = slice γ a g xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [grants, tickets, slice, ih]
    rfl

def returns (p : Program) (e : Expr) (m : Memory) (z : Int) : Prop :=
  Reaches p .all (.live [.eval e] [] m) (.final (.normal z))

variable {p : Program} {m : Memory} {z : Int} {e : Expr}

theorem executes {fuel : Nat}
    (ok : run p fuel (.live [.eval e] [] m) = some (.normal z)) : returns p e m z := by
  obtain ⟨_,path,done⟩ := run_sound (mode := .all) ok
  cases done
  exact path

def normalPost (Q : Int → Prop) : Logic.Post := fun _ o =>
  iprop(⌜match o with | .normal n => Q n | _ => True⌝)

theorem followNormal {Q : Int → Prop} {s : State}
    (path : Reaches p .all s (.final (.normal z)))
    (proof : ∀ γ, world γ {} ⊢ wp p s [] (normalPost Q)) : Q z := by
  obtain ⟨w, hw⟩ := observed path
  obtain ⟨n, hn⟩ := wp_walk (Φ := normalPost Q) (w := []) (φ := Q z) hw .rfl
  apply pure_soundness (PROP := Assertion)
  apply laterN_soundness (n := n)
  refine (show iprop(⊢ |==> ▷^[n] ⌜Q z⌝) from ?_).trans bupd_elim
  imod Logic.allocate ({} : Memory) with ⟨%γ,H⟩
  imodintro
  iapply (proof γ).trans hn $$ H

theorem consequence {fn : String} {layout : Scalar.Layout Int} {domain : List Int → Int → Prop}
    {cost : Nat} {post : Mutable.Post} {a : Addr} {g : Nat} {xs : List Int}
    {key : Int} {i : Info} {args : List Expr}
    (h : Contract p fn layout domain cost post)
    (values : List.Forall₂ (fun expr v => Eval p expr m v m) args
      ((layout a xs.length key).map Scalar.Arg.value))
    (valid : Range m a xs.length) (permit : domain xs key)
    (room : m.blocks.size + cost ≤ 2^31)
    (unique : ((grants a g xs).map Prod.fst).Nodup)
    (cells : (checkBatch m (grants a g xs)).isSome)
    (path : returns p (.call i fn args) m z) :
    ∃ ys, post xs key ys (.num z) ∧ ys.length = xs.length := by
  apply followNormal (Q := fun r => ∃ ys, post xs key ys (.num r) ∧ ys.length = xs.length) path
  intro γ
  have run := h γ m a g xs key i args values valid permit room [] []
  refine of_scalar.trans ((issue_checked unique cells).trans ?_)
  rw [grants_slice]
  refine (bupd_mono ?_).trans wp_update
  apply run.use
  intro exit out ev
  iintro ⟨-,⟨%ys,%v,%facts,-⟩⟩
  obtain ⟨rfl,ok,kind,len,_⟩ := facts
  rcases kind with rfl | ⟨r,rfl,_⟩
  · apply To.wp (t := finish [.unit]) (Segment.one rfl rfl)
    apply wp_end
    unfold normalPost
    iintro -
    ipureintro
    trivial
  · apply To.wp (t := .final (.normal r)) (Segment.one rfl rfl)
    apply wp_end
    unfold normalPost
    iintro -
    ipureintro
    exact ⟨ys,ok,len⟩

end Theseus.Framework.Buffer.Mutable.Concrete

import Theseus.Framework.Resumption

/-!
A direct three-argument initializer. A location expression can occur in
any of three positions in the evaluation order. The other two arguments
postincrement a second scalar. The contract sees both possible parameter
tuples. No commutativity or preferred order is assumed.
-/
noncomputable section
namespace Theseus.Framework.Resumption
open Logic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {k : Code} {vs : Stack}
  {φ : Condition} {a b : Addr} {x y : Int} {u v : Block}

def Dispatch (p : Program) (name : String) (site : Info) (k : Code) (vs : Stack)
    (_refId _countId : String) (a b : Addr) (g h : Nat) (x y : Int) (out : Memory)
    (φ : Condition) : Prop :=
  ∀ γ order args j l,
    ((j = y ∧ l = y+1) ∨ (j = y+1 ∧ l = y)) →
    gather order args = ([.loc a,.num j,.num l],vs) →
    world γ out ∗ point γ a g x ∗ point γ b h (y+1+1) ⊢
      wp p (.live (.invoke site name order :: k) args out) [] (post φ)

def incremented (v : Block) (y : Int) := {v with cells := v.cells.insert 0 (.num (y+1))}

def twice (m : Memory) (b : Addr) (v : Block) (y : Int) :=
  putInt (putInt m b v (y+1)) b (incremented v y) (y+1+1)

theorem issueTwice (γ : GName) (ref : HasInt m a u x) (counter : HasInt m b v y)
    (apart : a.block ≠ b.block) :
    world γ {} ⊢ |==> (world γ (twice m b v y) ∗
      point γ a u.generation x ∗ point γ b v.generation (y+1+1)) := by
  have begin := start_two (γ := γ) ref counter apart
  have step := write_point (γ := γ) counter (y+1)
  have again := write_point (γ := γ) (counter.put (y+1)) (y+1+1)
  unfold twice incremented
  iintro W
  imod begin $$ W with ⟨W,A,B⟩
  imod step $$ [$W $B] with ⟨W,B⟩
  imod again $$ [$W $B] with ⟨W,B⟩
  imodintro
  iframe

def inc (i j : Info) (id : String) := Expr.unary i "++" true (.var j id)

theorem Begin.increments {site i j l r f : Info} {name refId countId : String}
    (refAt : m.lookup refId = .ok (.loc a)) (counterAt : m.lookup countId = .ok (.loc b))
    (ref : HasInt m a u x) (counter : HasInt m b v y) (apart : a.block ≠ b.block)
    (ty₁ : i.ty = .int) (ty₂ : l.ty = .int)
    (first : m.modifiable (.loc b) = .ok ())
    (second : (putInt m b v (y+1)).modifiable (.loc b) = .ok ())
    (fits₁ : Fits (y+1)) (fits₂ : Fits (y+1+1))
    (dispatch : Dispatch p name site k vs refId countId a b u.generation v.generation x y
      (twice m b v y) φ) :
    Begin p (.live (.eval (.call site name
      [.var f refId,inc i j countId,inc l r countId]) :: k) vs m) φ := by
  intro γ
  have one {q t : Info} (ty : q.ty = .int) :
      Eval p (inc q t countId) m (.num y) (putInt m b v (y+1)) :=
    Eval.postinc (Eval.var counterAt) ty first counter.load fits₁ (counter.write _)
  have two {q t : Info} (ty : q.ty = .int) :
      Eval p (inc q t countId) (putInt m b v (y+1)) (.num (y+1)) (twice m b v y) :=
    Eval.postinc (Eval.var counterAt) ty second (counter.put (y+1)).load fits₂
      ((counter.put (y+1)).write _)
  refine Arguments.call3 (C := fun s => iprop(world γ {} ⊢ wp p s [] (post φ)))
    (fun _ _ h rest => To.wp h rest) (fun orders => wp_call_orders orders)
    (Eval.var refAt) (Eval.var (m := putInt m b v (y+1)) refAt)
    (Eval.var (m := twice m b v y) refAt)
    (one ty₁) (one ty₂) (two ty₁) (two ty₂) ?_
  intro order args cases
  have permissions := issueTwice γ ref counter apart
  rcases cases with h | h
  · exact permissions.trans ((bupd_mono
      (dispatch γ order args _ _ (.inl ⟨rfl,rfl⟩) h)).trans wp_update)
  · exact permissions.trans ((bupd_mono
      (dispatch γ order args _ _ (.inr ⟨rfl,rfl⟩) h)).trans wp_update)

end Theseus.Framework.Resumption

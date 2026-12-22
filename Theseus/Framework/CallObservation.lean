import Theseus.Framework.CallRefutation

/-! Observe one cell of the returned borrow in the caller continuation.
    Discard the call result, whether unit or integer, then perform a real
    lvalue-to-rvalue conversion on the caller's saved address. -/
noncomputable section
namespace Theseus.Framework.Buffer.Mutable.Concrete
open Logic Logic.Indexed Iris Iris.BI
local stepindex Nat
local bi (IProp CppGF)

def probe (e : Expr) (m : Memory) (a : Addr) (j : Nat) : State :=
  .live [.eval e, .drop, .cast ⟨.int,.prvalue,""⟩ "LValueToRValue"] [.loc (advance a j)] m

def reads (p : Program) (e : Expr) (m : Memory) (a : Addr) (j : Nat) (z : Int) : Prop :=
  Reaches p .all (probe e m a j) (.final (.normal z))

variable {p : Program} {m : Memory} {z : Int} {e : Expr} {a : Addr} {j : Nat}

theorem executesAt {fuel : Nat}
    (ok : run p fuel (probe e m a j) = some (.normal z)) : reads p e m a j z := by
  obtain ⟨_,path,done⟩ := run_sound (mode := .all) ok
  cases done
  exact path

private theorem afterCall {b : Block} {g : Nat} (v : Value)
    (cell : Slot m a b g .int .live (.num z)) :
    To p (.live [.drop, .cast ⟨.int,.prvalue,""⟩ "LValueToRValue"] [v,.loc a] m)
      (.final (.normal z)) := by
  let i := Info.mk .int .prvalue ""
  have ok : castValue m i.ty "LValueToRValue" (.loc a) = .ok (.num z) :=
    cell.load (by intro h; cases h)
  refine To.step (u := .live [.cast i "LValueToRValue"] [.loc a] m) rfl rfl ?_
  refine To.step (u := .live [] [.num z] m) ?_ rfl (Segment.one rfl rfl)
  change [applyCast i "LValueToRValue" [] [.loc a] m] = _
  simp [applyCast,pop,ok,Bind.bind,Except.bind]
  rfl

theorem consequenceAt {fn : String} {layout : Scalar.Layout Int} {domain : List Int → Int → Prop}
    {cost : Nat} {post : Mutable.Post} {a : Addr} {g : Nat} {xs : List Int}
    {key : Int} {i : Info} {args : List Expr} {j : Nat}
    (h : Contract p fn layout domain cost post)
    (values : List.Forall₂ (fun expr v => Eval p expr m v m) args
      ((layout a xs.length key).map Scalar.Arg.value))
    (valid : Range m a xs.length) (permit : domain xs key)
    (room : m.blocks.size + cost ≤ 2^31)
    (unique : ((grants a g xs).map Prod.fst).Nodup)
    (cells : (checkBatch m (grants a g xs)).isSome)
    (bound : j < xs.length)
    (path : reads p (.call i fn args) m a j z) :
    ∃ ys v, post xs key ys v ∧ ys.length = xs.length ∧ ys[j]? = some z := by
  apply followNormal (Q := fun r => ∃ ys v, post xs key ys v ∧
    ys.length = xs.length ∧ ys[j]? = some r) path
  intro γ
  have run := h γ m a g xs key i args values valid permit room
    [.drop, .cast ⟨.int,.prvalue,""⟩ "LValueToRValue"] [.loc (advance a j)]
  refine of_scalar.trans ((issue_checked unique cells).trans ?_)
  rw [grants_slice]
  refine (bupd_mono ?_).trans wp_update
  apply run.use
  intro exit out ev
  iintro ⟨W,⟨%ys,%v,%facts,S⟩⟩
  obtain ⟨rfl,ok,_,len,_⟩ := facts
  have atIndex := List.getElem?_eq_getElem (show j < ys.length by rwa [len])
  ihave %found := slice.lookup atIndex $$ [$W $S]
  obtain ⟨b,cell⟩ := found
  apply To.wp (afterCall v cell)
  apply wp_end
  unfold normalPost
  iintro -
  ipureintro
  exact ⟨ys,v,ok,len,atIndex⟩

end Theseus.Framework.Buffer.Mutable.Concrete

import Theseus.Library.Dynamic.Rollback

/-! Return a caught integer through the handler parameter. Both the
parameter and exception are retired before the final return instruction. -/

noncomputable section
namespace Theseus.Library.Dynamic.Rollback
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def base := ({} : Memory).enter

def handler (id pos : String) : Handlers :=
  [(some ⟨id,.int,false⟩,.block [.ret (some (.cast ⟨.int,.prvalue,pos⟩ "LValueToRValue"
    (.var ⟨.int,.lvalue,pos⟩ id)))])]

def resumeCatch (id pos : String) (fallback : Expr) : Code :=
  [.handler (handler id pos) [],.exec (.ret (some fallback)),.leave,.endCall "main" .int]

def returned : Memory :=
  {blocks := #[none,none,none,none]}

private def bound (id : String) (z : Int) : Memory :=
  { blocks := (restored base z).blocks.push
      (some {errorBlock z with storage := .auto}),
    scopes := [{names := [(id,⟨3,0⟩)], owned := [3]}, {}, {}] }

variable {p : Program} {id pos : String} {fallback : Expr} {z : Int}

set_option maxRecDepth 4096 in
theorem finish :
    To p (.live (.propagate (raised base) :: resumeCatch id pos fallback) [] (restored base z))
      (.live [.jump .ret,.endCall "main" .int] [.num z] returned) := by
  have bind : (restored base z).enter.bind id false (.num z) (some .int) = .ok (bound id z) := rfl
  have read : Eval p (.cast ⟨.int,.prvalue,pos⟩ "LValueToRValue"
      (.var ⟨.int,.lvalue,pos⟩ id)) (bound id z).enter (.num z) (bound id z).enter := by
    apply Eval.cast (v := .loc ⟨3,0⟩) (Eval.var (by simp [Memory.lookup,bound,Memory.enter,List.findSome?,List.lookup,Pure.pure,Except.pure]))
      (by decide)
    rfl
  unfold resumeCatch handler
  refine (Arguments.catchInt rfl (exception_live base z) bind).trans ?_
  refine Arguments.block.trans ((Arguments.ret read).trans ?_)
  refine (Arguments.jumpScope rfl).trans ((Arguments.jumpScope rfl).trans ?_)
  refine (Arguments.endCaught (out := {returned with scopes := [{},{}]}) rfl).trans ?_
  refine To.step (u := .live [.leave,.jump .ret,.endCall "main" .int]
    [.num z] {returned with scopes := [{},{}]}) rfl rfl ?_
  exact Arguments.leave rfl

theorem empty (j : Nat) (b : Block) : returned.blocks[j]? ≠ some (some b) := by
  rintro h
  have lt : j < 4 := (Array.getElem?_eq_some_iff.mp h).choose
  match j with
  | 0 | 1 | 2 | 3 => cases h
  | _+4 => omega

def Entry (p : Program) (stmt : Stmt) (id pos : String) (fallback : Expr) :=
  initial p = .live [.exec (.block [.attempt stmt (handler id pos),.ret (some fallback)]),
    .endCall "main" .int] [] {}

theorem verify {stmt : Stmt} (entry : Entry p stmt id pos fallback)
    (body : ∀ γ, Rule γ p (.live (.exec stmt :: resumeCatch id pos fallback) [] base)
      base iprop(emp) (resumeCatch id pos fallback) [] (raisedPost base z)) :
    VerifiedMain p (· = z) (fun _ => False) := by
  intro γ
  unfold Entry at entry
  rw [entry]
  apply To.wp Arguments.block
  apply To.wp Arguments.attempt
  have tr : initialWorld γ (.live [] [] {}) ⊢ heap γ base ∗ emp := by
    change iprop(world γ {} ⊢ heap γ base ∗ emp)
    have keep : heap γ {} ⊢ heap γ base := heap.transport (fun _ _ h => h) rfl
    iintro H
    ihave H := of_scalar.trans keep $$ H
    iframe
  refine tr.trans ((body γ).use ?_)
  intro exit out events
  unfold raisedPost
  iintro ⟨H,%h⟩
  obtain ⟨rfl,rfl,rfl,_,_⟩ := h
  simp only [resume,List.nil_append]
  iapply (finish (id := id) (pos := pos) (fallback := fallback) (z := z)).wp
    ((Arguments.mainReturn (m := returned) rfl).wp (wp_end ?_)) $$ H
  iintro _
  unfold results
  ipureintro
  rfl

end Theseus.Library.Dynamic.Rollback

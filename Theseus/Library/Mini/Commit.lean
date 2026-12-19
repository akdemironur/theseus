import Theseus.Library.LocalReference
import Theseus.Library.Mini.AssignExact
import Theseus.Logic.JoinedCall

/-! The nonthrowing publication step of both growth methods binds a
reference to the receiver and move assigns the completed temporary.
The local reference owns no additional object. -/
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed

structure Commit where
  aliasId : String
  tmpId : String
  derefPos : String
  thisPos : String
  lhsPos : String
  addrPos : String
  castPos : String
  srcPos : String

namespace Commit
open Source

def selfRef (c : Commit) := deref c.derefPos ty (Source.readVar c.thisPos "this" (.ptr ty))
def declaration (c : Commit) := Stmt.seq [.decl ⟨c.aliasId,ty,true⟩ c.selfRef]
def destination (c : Commit) := addr c.addrPos ty (variableAt c.lhsPos c.aliasId ty)
def donor (c : Commit) := Expr.cast (info c.castPos ty .xvalue) "NoOp" (variableAt c.srcPos c.tmpId ty)
def call (c : Commit) := Expr.call (info c.lhsPos ty .lvalue) assignName [c.destination,c.donor]

def named (c : Commit) (m : Memory) (s : Site) (sc : Scope) (rest : List Scope) :=
  LocalReference.alias m sc rest c.aliasId s.loc

variable {p : Program} {m out : Memory} {s t : Site} {q v : State} {b : Budget}
  {c : Commit} {k : Code} {vs : Stack} {sc : Scope} {rest : List Scope}

theorem bind (h : Ready m s q) (ctx : Context m s q) (scope : m.scopes = sc :: rest) :
    Exec p c.declaration m (c.named m s sc rest) := by
  have rhs : Eval p c.selfRef m (.loc s.loc) m :=
    Eval.dereference (readSelf (ctx.inside h.vector) c.thisPos) h.layout.vector.direct.designate
  exact LocalReference.declare rhs scope h.layout.vector.direct.element (fun _ _ => rfl)

theorem lookup (scope : m.scopes = sc :: rest) (ids : c.tmpId ≠ c.aliasId)
    (look : m.lookup c.tmpId = .ok (.loc t.loc)) :
    (c.named m s sc rest).lookup c.tmpId = .ok (.loc t.loc) := by
  simp [Memory.lookup,scope] at look
  simp [named,LocalReference.alias,LocalReference.named,Memory.lookup,List.findSome?,
    List.lookup,beq_eq_false_iff_ne.mpr ids]
  exact look

theorem run (link : Header.Linked library p) (h : Ready m s q) (tmp : Ready m t v)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (shared : v.plan = q.plan)
    (apart : ∀ j, q.owns s j → ¬v.owns t j) (ctx : Context m s q)
    (scope : m.scopes = sc :: rest) (ids : c.tmpId ≠ c.aliasId)
    (look : m.lookup c.tmpId = .ok (.loc t.loc))
    (ordinary : Object.Ordinary k) (space : m.blocks.size + 2*q.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.exec c.declaration :: .exec (.eval c.call) :: k) vs m)
        (.live k vs out) (releases q.items) ∧
      Reclaim (c.named m s sc rest) out (2*q.size+2) (writes s t q) q.dynamic ∧
      Ready out s v ∧ Ready out t (State.empty v.plan) ∧ PlanAt out q.plan (counted b q.items) := by
  let mid := c.named m s sc rest
  have rt : mid.constantFloor = none := LocalReference.runtime scope h.runtime
  have left : Ready mid s q := h.extend (fun _ _ => rfl) rt
  have right : Ready mid t v := tmp.extend (fun _ _ => rfl) rt
  have charged : PlanAt mid q.plan b := budget.transport (fun _ _ _ => rfl) rt
  have lhs : Eval p c.destination mid (.ptr s.loc) mid :=
    Object.addressOf (Eval.var LocalReference.lookup) left.layout.vector.direct.address
  have rhs : Eval p c.donor mid (.loc t.loc) mid :=
    Eval.cast (Eval.var (lookup scope ids look)) (by decide) rfl
  obtain ⟨out,path,step,held,reset,final⟩ :=
    Transfer.assign (i := info c.lhsPos ty .lvalue) (k := .drop :: k)
      (order := [0,1]) (stack := .loc t.loc :: .ptr s.loc :: vs) (vs := vs)
      link left right charged legal shared apart rfl (fun _ _ => ordinary _ _) space
  have evals := Segment.call2 path (by intro bad; cases bad) lhs rhs
  have endCall : To p (.live (.drop :: k) (.loc s.loc :: vs) out) (.live k vs out) :=
    Segment.one rfl rfl
  have start : To p (.live (.exec c.declaration :: .exec (.eval c.call) :: k) vs m)
      (.live (.eval c.call :: .drop :: k) vs mid) :=
    (bind h ctx scope _ _).trans (Segment.one rfl rfl)
  refine ⟨out,?_,step,held,reset,final⟩
  simpa only [List.nil_append,List.append_nil] using start.trans (evals.trans endCall)

end Commit
end Theseus.Library.Mini.Transfer

import Theseus.Applications.Growth.Append
import Theseus.Library.Mini.AssignExact
import Theseus.Library.LocalReference

/-! Move assignment is a separately verified callee. Bind its receiver and
donor from the selected operands, then drain the moved-from temporary. -/
namespace Theseus.Applications.Rebuild.Publication
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed

def named (m : Memory) (s : Site) (sc : Scope) (rest : List Scope) :=
  LocalReference.alias m sc rest Syntax.target.1.id s.loc

variable {p : Program} {m out : Memory} {s t : Site} {q v : Mini.State} {b : Budget}
  {k : Code} {vs : Stack} {sc : Scope} {rest : List Scope}

theorem bind (h : Ready m s q) (ctx : Context m s q) (scope : m.scopes = sc :: rest) :
    Exec p Syntax.bindSelf m (named m s sc rest) := by
  have rhs : Eval p Syntax.target.2 m (.loc s.loc) m :=
    Eval.dereference (Transfer.readSelf (ctx.inside h.vector) (cpp_position% Syntax.receiver))
      h.layout.vector.direct.designate
  exact LocalReference.declare (id:=Syntax.target.1.id) (t:=ty)
    rhs scope h.layout.vector.direct.element (fun _ _ => rfl)

theorem move (link : Header.Linked library p) (h : Ready m s q) (tmp : Ready m t v)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (shared : v.plan = q.plan)
    (apart : ∀ j, q.owns s j → ¬v.owns t j) (ctx : Context m s q)
    (scope : m.scopes = sc :: rest)
    (look : m.lookup Syntax.tmp.1.id = .ok (.loc t.loc))
    (ordinary : Object.Ordinary k) (space : m.blocks.size + 2*q.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.exec Syntax.bindSelf :: .exec Syntax.move :: k) vs m)
        (.live k vs out) (releases q.items) ∧
      Reclaim (named m s sc rest) out (2*q.size+2) (Transfer.writes s t q) q.dynamic ∧
      Ready out s v ∧ Ready out t (Mini.State.empty v.plan) ∧
      PlanAt out q.plan (counted b q.items) := by
  let mid := named m s sc rest
  have rt : mid.constantFloor = none := LocalReference.runtime scope h.runtime
  have left : Ready mid s q := h.extend (fun _ _ => rfl) rt
  have right : Ready mid t v := tmp.extend (fun _ _ => rfl) rt
  have charged : PlanAt mid q.plan b := budget.transport (fun _ _ _ => rfl) rt
  have lhs : Eval p Syntax.destinationAddr mid (.ptr s.loc) mid :=
    Object.addressOf (Eval.var LocalReference.lookup) left.layout.vector.direct.address
  have donor : mid.lookup Syntax.tmp.1.id = .ok (.loc t.loc) := by
    have ids : Syntax.tmp.1.id ≠ Syntax.target.1.id := by decide
    simp [Memory.lookup,scope] at look
    simp [mid,named,LocalReference.alias,LocalReference.named,Memory.lookup,List.findSome?,
      List.lookup,beq_eq_false_iff_ne.mpr ids]
    exact look
  have rhs : Eval p Syntax.donor mid (.loc t.loc) mid := Eval.cast (Eval.var donor) (by decide) rfl
  obtain ⟨out,path,step,held,reset,final⟩ :=
    Transfer.assign (i:=Syntax.assign.info) (k:=.drop :: k)
      (order:=[0,1]) (stack:=.loc t.loc :: .ptr s.loc :: vs) (vs:=vs)
      link left right charged legal shared apart rfl (fun _ _ => ordinary _ _) space
  exact ⟨out,(bind h ctx scope _ _).trans (Framework.Branch.discard lhs rhs path),
    step,held,reset,final⟩

open Theseus.Library.Dynamic

def locals (t : Site) (j i : Nat) := j = i ∨ t.owns i
def touched (t : Site) (j : Nat) (r : Plan) (i : Nat) := locals t j i ∨ r.owns i

variable {p : Program} {m out : Memory} {s t : Site} {q v : Mini.State} {r : Plan}
  {b : Budget} {k : Code} {vs : Stack} {sc : Scope} {rest : List Scope}
  {j : Nat} {block : Block}

private theorem scope_effect (rt : m.constantFloor = none)
    (count : m.blocks[j]? = some (some block))
    (delta : Reclaim (released m j) out 2 ((Mini.State.empty r).touches t) ((Mini.State.empty r).owns t)) :
    Reclaim m out 2 (touched t j r) (locals t j) := by
  have first : Reclaim m (released m j) 0 (touched t j r) (Eq j) := by
    refine ⟨rfl,rt,released_size _ _,?_,?_,?_,?_⟩
    · intro a lo hi
      rw [released_size] at hi
      omega
    · intro a dead
      by_cases eq : a = j
      · rw [eq]; exact released_at count
      exact (released_other m eq).trans dead
    · rintro _ rfl
      exact released_at count
    · exact fun _ _ no => released_other m (fun eq => no (.inl (.inl eq.symm)))
  have second : Reclaim (released m j) out 2 (touched t j r) t.owns := by
    refine delta.mono ?_ (fun _ own => .inl own)
    rintro i ((hit|⟨nz,_⟩|⟨_,mem,_⟩)|pl)
    · exact .inl (.inr hit)
    · exact (nz rfl).elim
    · cases mem
    · exact .inr pl
  exact first.trans second

theorem cleanup (link : Header.Linked library p)
    (tmp : Ready m t (Mini.State.empty r)) (budget : PlanAt m r b) (legal : b.Legal)
    (scope : Scan.ScopeOf m t j) (free : ¬t.owns j) (external : ¬r.owns j)
    (simple : ScalarExit.Simple block) (nz : j ≠ 0) (count : m.blocks[j]? = some (some block))
    (space : m.blocks.size+2 ≤ 2^31) :
    ∃ out, Segment p (.live (.leave :: k) vs m) (.live (.expire :: k) vs out) [t.entry] ∧
      Reclaim m out 2 (touched t j r) (locals t j) ∧ PlanAt out r b := by
  let tail := Instr.expire :: k
  have header : m.blocks[t.root]? = some (some (t.header .live)) :=
    tmp.layout.vector.direct.present
  have order := Framework.Retirement.Pair.order scope count simple.2.2.1 header rfl
    (fun eq => free (by rw [eq];simp [Site.owns]))
  have leave := ScalarExit.destroy (p := p) (k := .destroy dtorName (.loc t.loc) :: tail)
    (vs := vs) simple nz count
  have kept : Ready (released m j) t (Mini.State.empty r) :=
    tmp.transport (fun a hit _ => released_other _ (by
      rintro rfl
      rcases hit with (own|⟨nz,_⟩|⟨_,mem,_⟩)|pl
      · exact free own
      · exact nz rfl
      · cases mem
      · exact external pl)) tmp.runtime
  have plan : PlanAt (released m j) r b :=
    budget.transport (fun _ own _ => released_other _ (by rintro rfl; exact external own)) tmp.runtime
  obtain ⟨out,run,effect,after⟩ := Mini.destroy (k := tail) (vs := vs) link kept plan legal
    (by rw [released_size]; exact space)
  exact ⟨out,Framework.Retirement.normal order (by simp) (leave.trans run),scope_effect tmp.runtime count effect,after⟩

def footprint (s t : Site) (q : Mini.State) (j a : Nat) := q.touches s a ∨ locals t j a
def retired (t : Site) (q : Mini.State) (j a : Nat) := q.dynamic a ∨ locals t j a

variable {p : Program} {m mid out : Memory} {s t : Site} {q v : Mini.State}
  {b : Budget} {k : Code} {vs : Stack} {sc : Scope} {rest : List Scope}
  {j : Nat} {block : Block}

private theorem retain (tmp : Ready m t v) (apart : ∀ a, q.owns s a → ¬v.owns t a)
    (outside : ¬q.touches s j) (free : ¬v.touches t j)
    (h : Ready mid s v) (plan : PlanAt out v.plan b)
    (effect : Reclaim mid out 2 (touched t j v.plan) (locals t j)) : Ready out s v := by
  refine h.replan plan.layout ?_
  intro a own lt
  refine effect.same a lt ?_
  rintro ((rfl|src)|pl)
  · exact own.elim (fun hit => outside (.inl (.inl hit))) (fun hit => free (.inl (.inr hit)))
  · exact own.elim (fun hit => apart _ (.inl hit) (.inl src)) (tmp.layout.distinct _ src)
  · exact h.layout.external _ own pl

theorem finish (link : Header.Linked library p) (h : Ready m s q) (tmp : Ready m t v)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (shared : v.plan = q.plan)
    (apart : ∀ a, q.owns s a → ¬v.owns t a) (ctx : Context m s q)
    (scope : m.scopes = sc :: rest)
    (look : m.lookup Syntax.tmp.1.id = .ok (.loc t.loc))
    (ordinary : Object.Ordinary k) (space : m.blocks.size + 2*q.size + 4 ≤ 2^31)
    (owned : sc.owned = [j,t.root]) (exits : sc.exits = [(dtorName,.loc t.loc)])
    (outside : ¬q.touches s j) (free : ¬v.touches t j)
    (simple : ScalarExit.Simple block) (nz : j ≠ 0) (count : m.blocks[j]? = some (some block)) :
    ∃ out, Segment p (.live (.exec Syntax.bindSelf :: .exec Syntax.move :: .leave :: k) vs m)
        (.live (.expire :: k) vs out) (releases q.items ++ [t.entry]) ∧
      Reclaim (named m s sc rest) out (2*q.size+4) (footprint s t q j) (retired t q j) ∧
      Ready out s v ∧ PlanAt out q.plan (counted b q.items) := by
  obtain ⟨mid,path,effect,left,right,plan⟩ := move (k := .leave :: k) (vs := vs) link h tmp
    budget legal shared apart ctx scope look (fun _ _ => ordinary _ _) (by omega)
  have cs : Scan.ScopeOf mid t j := ⟨LocalReference.named sc Syntax.target.1.id s.loc,rest,
    effect.scopes,owned,exits⟩
  have no : ¬t.owns j := fun hit => free (.inl (.inl hit))
  have idx : mid.blocks[j]? = some (some block) :=
    (effect.same j (Array.getElem?_eq_some_iff.mp count).choose (not_or_intro outside no)).trans count
  have charged : PlanAt mid v.plan (counted b q.items) := shared.symm ▸ plan
  have sz : mid.blocks.size = m.blocks.size+(2*q.size+2) := effect.size
  obtain ⟨out,exit,delta,after⟩ := cleanup (k := k) (vs := vs) link right charged
    (counted_legal legal _) cs no (fun hit => free (.inr hit)) simple nz idx (by omega)
  have first := effect.mono (V := footprint s t q j) (F := q.dynamic)
    (fun _ hit => hit.imp id Or.inr) (fun _ hit => hit)
  have second := delta.mono (V := footprint s t q j) (F := locals t j)
    (fun _ hit => hit.elim Or.inr (fun pl => .inl (.inr (shared ▸ pl)))) (fun _ hit => hit)
  exact ⟨out,path.trans exit,first.trans second,retain tmp apart outside free left after delta,
    shared ▸ after⟩

end Theseus.Applications.Rebuild.Publication

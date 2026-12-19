import Theseus.Library.Mini.CommitCleanup

/-! Finish publication, the private scope and scalar cleanup. The same
proof applies after either the copy loop or a nonthrowing move loop. -/
namespace Theseus.Library.Mini.Transfer.Commit
open Logic Logic.Indexed

def footprint (s t : Site) (q : State) (j a : Nat) := q.touches s a ∨ locals t j a
def retired (t : Site) (q : State) (j a : Nat) := q.dynamic a ∨ locals t j a

variable {p : Program} {m mid out : Memory} {s t : Site} {q v : State}
  {b : Budget} {k : Code} {vs : Stack} {sc : Scope} {rest : List Scope}
  {j : Nat} {block : Block} {c : Commit}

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
    (scope : m.scopes = sc :: rest) (ids : c.tmpId ≠ c.aliasId)
    (look : m.lookup c.tmpId = .ok (.loc t.loc))
    (ordinary : Object.Ordinary k) (space : m.blocks.size + 2*q.size + 4 ≤ 2^31)
    (owned : sc.owned = [j,t.root]) (exits : sc.exits = [(dtorName,.loc t.loc)])
    (outside : ¬q.touches s j) (free : ¬v.touches t j)
    (simple : ScalarExit.Simple block) (nz : j ≠ 0) (count : m.blocks[j]? = some (some block)) :
    ∃ out, Segment p (.live (.exec c.declaration :: .exec (.eval c.call) :: .leave :: k) vs m)
        (.live (.expire :: k) vs out) (releases q.items ++ [t.entry]) ∧
      Reclaim (c.named m s sc rest) out (2*q.size+4) (footprint s t q j) (retired t q j) ∧
      Ready out s v ∧ PlanAt out q.plan (counted b q.items) := by
  obtain ⟨mid,path,effect,left,right,plan⟩ := c.run (k := .leave :: k) (vs := vs) link h tmp
    budget legal shared apart ctx scope ids look (fun _ _ => ordinary _ _) (by omega)
  have cs : Copy.ScopeOf mid t j := ⟨LocalReference.named sc c.aliasId s.loc,rest,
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

end Theseus.Library.Mini.Transfer.Commit

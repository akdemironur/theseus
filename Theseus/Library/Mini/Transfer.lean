import Theseus.Library.Mini.Columns
import Theseus.Library.Mini.MoveModel

/-! The transfer reads the four fields through the bound reference and
overwrites the old record in source order. Resetting the donor uses the
same column writes for both move construction and move assignment. -/
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed

variable {m mid out : Memory} {s t : Site} {q r original : State} {p : Program} {k : Code}
  {vs : Stack} {id : String} {b : Budget}

private theorem zero (pos : String) : Eval p (.lit (Source.info pos) 0) m (.num 0) m := by
  rw [← show literal (Source.info pos) 0 = .num 0 by simp only [literal,Source.info]; rfl]
  exact Eval.lit

theorem reset (v : VectorAt m t r) (look : m.lookup id = .ok (.loc t.loc))
    (d a n b c e : String) :
    ∃ out, To p (.live ((Source.reset id d a n b c e).map Instr.exec ++ k) vs m)
        (.live k vs out) ∧ Changes m out 0 t.owns ∧ VectorAt out t (State.empty r.plan) := by
  let z := State.empty r.plan
  let m₁ := Column.data.write m t r z
  let q₁ := Column.data.update r z
  let m₂ := Column.count.write m₁ t q₁ z
  let q₂ := Column.count.update q₁ z
  let m₃ := Column.capacity.write m₂ t q₂ z
  have v₁ : VectorAt m₁ t q₁ := v.replace .data z
  have v₂ : VectorAt m₂ t q₂ := v₁.replace .count z
  have first : Exec p (.eval (.binary (Source.info d tableTy .lvalue) "="
      (Source.refField id d Source.data) (Source.null a tableTy))) m m₁ :=
    Exec.discard (eval_assign (Eval.cast Eval.lit (by decide) rfl) (v.select .data look d) v.data)
  have next : Exec p (.eval (.binary (Source.info n .int .lvalue) "="
      (Source.refField id n Source.count) (.lit (Source.info b) 0))) m₁ m₂ :=
    Exec.discard (eval_assign (zero b)
      (v₁.select .count look n) v₁.count)
  have last : Exec p (.eval (.binary (Source.info c .int .lvalue) "="
      (Source.refField id c Source.capacity) (.lit (Source.info e) 0))) m₂ m₃ :=
    Exec.discard (eval_assign (zero e)
      (v₂.select .capacity look c) v₂.capacity)
  exact ⟨m₃,(first _ _).trans ((next _ _).trans (last _ _)),
    (v.change .data z).trans ((v₁.change .count z).trans (v₂.change .capacity z)),
    v₂.replace .capacity z⟩

structure Access (m : Memory) (s : Site) (original q : State) (t : Site) (r : State) : Prop where
  ctx : Context m s original
  target : VectorAt m s q
  donor : VectorAt m t r
  binding : m.lookup "d24" = .ok (.loc t.loc)
  disjoint : ∀ j, s.owns j → ¬t.owns j

theorem Access.after (h : Access m s original q t r) (u : Column) :
    Access (u.write m s q r) s original (u.update q r) t r := by
  have rt := h.target.plan.runtime
  have change := h.target.change u r
  refine ⟨?_,h.target.replace u r,h.donor.transport
    (fun j owned lt => change.same j lt (fun hit => h.disjoint j hit owned)) rt,
    h.binding,h.disjoint⟩
  obtain ⟨j,look,nz,outside,present⟩ := h.ctx.bound
  exact ⟨j,look,nz,outside,(change.same j (Array.getElem?_eq_some_iff.mp present).choose
    (fun hit => outside (.inl (.inl hit)))).trans present⟩

theorem Access.copy (h : Access m s original q t r) (u : Column) (lhs rhs : String) :
    Exec p (Source.copyField lhs rhs u.field) m (u.write m s q r) :=
  Exec.discard (eval_assign (h.donor.read u h.binding rhs)
    ((h.ctx.inside h.target).select u lhs) (h.target.slot u))

theorem take (h : Access m s original q t r) :
    ∃ out, To p (.live (Source.takeFields.map Instr.exec ++ k) vs m)
        (.live k vs out) ∧ Changes m out 0 s.owns ∧ Access out s original r t r := by
  let a := h.after .plan
  let b := a.after .data
  let c := b.after .count
  exact ⟨_,(h.copy .plan "92:7" "92:14" _ _).trans
      ((a.copy .data "93:7" "93:14" _ _).trans
      ((b.copy .count "94:7" "94:11" _ _).trans (c.copy .capacity "95:7" "95:13" _ _))),
    (h.target.change .plan r).trans ((a.target.change .data r).trans
      ((b.target.change .count r).trans (c.target.change .capacity r))),c.after .capacity⟩

theorem transfer (h : Access m s original q t r) :
    ∃ out, To p (.live ((Source.takeFields ++ Source.assignReset).map Instr.exec ++ k) vs m)
        (.live k vs out) ∧ Changes m out 0 (fun j => s.owns j ∨ t.owns j) ∧
      VectorAt out s r ∧ VectorAt out t (State.empty r.plan) := by
  obtain ⟨mid,run,change,after⟩ := take (p := p) (k := Source.assignReset.map Instr.exec ++ k)
    (vs := vs) h
  obtain ⟨out,path,writes,done⟩ := reset (p := p) (k := k) (vs := vs) after.donor after.binding
    "96:7" "96:16" "97:7" "97:13" "98:7" "98:15"
  exact ⟨out,run.trans path,(change.widen (fun _ h => .inl h)).trans
    (writes.widen (fun _ h => .inr h)),after.target.transport
      (fun j hit lt => writes.same j lt (h.disjoint j hit)) done.plan.runtime,done⟩

/-! Disjoint vectors with one common plan can exchange ownership by
transferring the complete fields and resetting the donor. No member
write can overwrite an element or change the table contents. -/
theorem empty (v : VectorAt m t (State.empty q.plan)) (plan : PlanLayout m q.plan)
    (external : ∀ j, t.owns j → ¬q.plan.owns j) : Ready m t (State.empty q.plan) := by
  refine Ready.build v plan .zero (by simp [State.empty]) (State.empty_legal _) ?_ ?_
  · rintro j (obj|⟨pos,_⟩|⟨_,hx,_⟩)
    · exact external _ obj
    · exact (pos rfl).elim
    · cases hx
  · simp [State.empty,State.dynamic,Mini.inside]

theorem adopt (donor : Ready m t r) (v : VectorAt out s r) (plan : PlanLayout out r.plan)
    (keep : ∀ j, r.dynamic j → Kept m out j) (external : ∀ j, s.owns j → ¬r.plan.owns j)
    (distinct : ∀ j, s.owns j → ¬r.dynamic j) : Ready out s r := by
  have rt := v.data.runtime
  refine Ready.build v plan ?_ (fun x hx => (donor.items _ hx).transport
    (fun j hit => keep j (.inr ⟨x,hx,hit⟩)) rt) donor.layout.legal ?_ distinct
  · have saved : r.cap ≠ 0 → out.blocks[r.table]? = m.blocks[r.table]? := by
      intro nz
      have hit : r.dynamic r.table := .inl ⟨nz,rfl⟩
      exact keep _ hit (donor.present (.inl (.inr hit)))
    have table := donor.table
    rcases r with ⟨p,j,xs,cap⟩
    cases table with
    | zero => exact .zero
    | live tab => exact Backing.transport (.live tab) (saved (Nat.ne_of_gt tab.positive)) rt
  · rintro j (site|dyn)
    · exact external j site
    · exact donor.layout.external _ (.inr dyn)

theorem updates (target : ∀ j, s.owns j → ¬q.plan.owns j) (donor : Ready m t r)
    (shared : r.plan = q.plan) (apart : ∀ j, q.owns s j → ¬r.owns t j)
    (change : Changes m out 0 (fun j => s.owns j ∨ t.owns j))
    (left : VectorAt out s r) (right : VectorAt out t (State.empty r.plan))
    (plan : PlanAt m q.plan b) :
    Ready out s r ∧ Ready out t (State.empty r.plan) ∧ PlanAt out q.plan b := by
  have external (j : Nat) (hit : s.owns j) : ¬r.plan.owns j :=
    shared.symm ▸ target j hit
  have distinct (j : Nat) (hit : s.owns j) : ¬r.dynamic j :=
    fun dyn => apart j (.inl hit) (.inr dyn)
  have keep (j : Nat) (dyn : r.dynamic j) : Kept m out j :=
    fun lt => change.same j lt (fun hit => hit.elim
      (fun member => distinct _ member dyn) (fun member => donor.layout.distinct _ member dyn))
  have live := plan.transport (out := out) (fun j owns lt => change.same j lt
    (fun hit => hit.elim (fun member => target j member owns)
      (fun member => donor.layout.external j (.inl member) (shared.symm ▸ owns)))) left.data.runtime
  have now : PlanLayout out r.plan := shared.symm ▸ live.layout
  exact ⟨adopt donor left now keep external distinct,
    empty (q := r) right now (fun j member => donor.layout.external j (.inl member)),live⟩

end Theseus.Library.Mini.Transfer

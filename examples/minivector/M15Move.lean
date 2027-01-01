import M14Failure

/-! An automatic reference declaration with an ordinary glvalue
initializer. Binding adds a name and neither allocates storage nor
schedules destruction of the referent. -/
namespace Theseus.Library.LocalReference
open Logic

def named (s : Scope) (id : String) (a : Addr) : Scope :=
  {s with names := (id,a) :: s.names}

def referenceScope (m : Memory) (s : Scope) (rest : List Scope) (id : String) (a : Addr) : Memory :=
  ⟨m.blocks,named s id a :: rest⟩

variable {m mid : Memory} {sc : Scope} {rest : List Scope} {p : Program}
  {e : Expr} {a : Addr} {b : Block} {id : String} {t : Ty}

theorem runtime (scopes : mid.scopes = sc :: rest) (rt : mid.constantFloor = none) :
    (referenceScope mid sc rest id a).constantFloor = none := by
  rw [Memory.constantFloor,scopes] at rt
  exact rt

theorem lookup : (referenceScope mid sc rest id a).lookup id = .ok (.loc a) := by
  simp [Memory.lookup,referenceScope,named,List.lookup]
  rfl

theorem declare (eval : Eval p e m (.loc a) mid) (scopes : mid.scopes = sc :: rest)
    (present : mid.element a = .ok b)
    (simple : ∀ k vs, referenceCode ⟨id,t,true⟩ e k vs m =
      .live (.eval e :: .bind e.info ⟨id,t,true⟩ :: k) vs m) :
    Exec p (.seq [.decl ⟨id,t,true⟩ e]) m (referenceScope mid sc rest id a) := by
  have bind : mid.bind id true (.loc a) = .ok (referenceScope mid sc rest id a) := by
    simp [Memory.bind,present,Bind.bind,Except.bind]
    cases mid
    simp only at scopes
    subst_vars
    rfl
  intro k vs
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval e :: .bind e.info ⟨id,t,true⟩ :: k) vs m)
    (congrArg (fun x => [x]) (simple k vs)) rfl ?_
  refine (eval _ _).trans (Segment.one ?_ rfl)
  change [Theseus.declare e.info ⟨id,t,true⟩ k (.loc a :: vs) mid] = _
  simp [Theseus.declare,checked,pop,bindParam,bind,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Theseus.Library.LocalReference

namespace Theseus.Library.Mini.Source

def refField (id pos : String) (f : Param) :=
  Expr.member (info pos f.ty .lvalue) (variableAt pos id ty) f.id
def refLoad (id pos : String) (f : Param) := read pos f.ty (refField id pos f)
def reset (id d a n b c e : String) := [
  Stmt.eval (.binary (info d tableTy .lvalue) "=" (refField id d data) (null a tableTy)),
  Stmt.eval (.binary (info n .int .lvalue) "=" (refField id n count) (.lit (info b) 0)),
  Stmt.eval (.binary (info c .int .lvalue) "=" (refField id c capacity) (.lit (info e) 0))]
def compare := Expr.binary (info "89:9" .bool) "!=" (readVar "89:9" "this" (.ptr ty))
  (addr "89:17" ty (variableAt "89:18" "d15" ty))
def copyField (pos rhs : String) (f : Param) := Stmt.eval
  (.binary (info pos f.ty .lvalue) "=" (field pos f) (refLoad "d15" rhs f))
def takeFields := [
  copyField "92:7" "92:14" plan,copyField "93:7" "93:14" data,
  copyField "94:7" "94:11" count,copyField "95:7" "95:13" capacity]
def assignReset := reset "d15" "96:7" "96:16" "97:7" "97:13" "98:7" "98:15"
def assignSteps := discard "90:7" "91:7" "91:16" ++ takeFields ++ assignReset
def vectorReturn := Stmt.ret (some (deref "100:12" ty (readVar "100:13" "this" (.ptr ty))))
def vectorAssignBody := [Stmt.branch compare (.block assignSteps) .skip,vectorReturn]
def assign : Func := ⟨assignName,[receiver ty,⟨"d15",ty,true⟩],ty,.seq [.block vectorAssignBody],true⟩

variable {p : Program} (link : p = App.program)
include link
theorem assign_def : p.funcs.find? (·.name == assignName) = some assign := by subst p; rfl

end Theseus.Library.Mini.Source

/-! A field projection and write rule shared by transfer and reset.
Intermediate records are well-typed even when sizes and table ownership
have not yet reached a public operation boundary. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

namespace Column

def update (u : Column) (q r : State) : State :=
  match u with
  | .plan => {q with plan := r.plan}
  | .data => {q with table := r.table}
  | .count => {q with items := r.items}
  | .capacity => {q with cap := r.cap}

def write (u : Column) (m : Memory) (s : Site) (q r : State) :=
  put m (u.addr s) (u.image s q) (u.value r)

theorem owns (u : Column) (s : Site) : s.owns (u.addr s).block := by
  cases u <;> simp [Site.owns,addr,number]

theorem readable (u : Column) (q : State) : u.value q ≠ .uninit := by
  cases u <;> intro bad <;> cases bad

end Column

variable {m : Memory} {s : Site} {q : State} {phase : Phase} {p : Program} {id : String}

theorem VectorAt.slot (v : VectorAt m s q phase) (u : Column) :
    Slot m (u.addr s) (u.image s q) 0 u.field.ty .live (u.value q) := by
  cases u
  · exact v.plan
  · exact v.data
  · exact v.count
  · exact v.capacity

theorem VectorAt.select (v : VectorAt m s q phase) (u : Column)
    (look : m.lookup id = .ok (.loc s.loc)) (pos : String) :
    Eval p (Source.refField id pos u.field) m (.loc (u.addr s)) m := by
  apply Eval.member (Eval.var look)
  cases u
  · exact v.layout.direct.member (f := ⟨"field:MiniVector/plan",false,some s.plan,0⟩) rfl rfl
  · exact v.layout.direct.member (f := ⟨"field:MiniVector/data",false,some s.data,8⟩) rfl rfl
  · exact v.layout.direct.member (f := ⟨"field:MiniVector/n",false,some s.count,16⟩) rfl rfl
  · exact v.layout.direct.member (f := ⟨"field:MiniVector/cap",false,some s.capacity,20⟩) rfl rfl

theorem VectorAt.read (v : VectorAt m s q phase) (u : Column)
    (look : m.lookup id = .ok (.loc s.loc)) (pos : String) :
    Eval p (Source.refLoad id pos u.field) m (u.value q) m :=
  eval_read (v.select u look pos) (v.slot u) (u.readable _)

theorem Inside.select (h : Inside m s q phase) (u : Column) (pos : String) :
    Eval p (Source.field pos u.field) m (.loc (u.addr s)) m := by
  cases u
  · exact h.plan _
  · exact h.data _
  · exact h.count _
  · exact h.capacity _

theorem VectorAt.change (v : VectorAt m s q phase) (u : Column) (r : State) :
    Changes m (u.write m s q r) 0 s.owns :=
  Changes.write (v.slot u) _ (u.owns s)

theorem VectorAt.replace (v : VectorAt m s q phase) (u : Column) (r : State) :
    VectorAt (u.write m s q r) s (u.update q r) phase := by
  have rt := v.plan.runtime
  have changed := (v.slot u).after (u.typed r)
  have other (c : Column) (ne : (u.addr s).block ≠ (c.addr s).block) :=
    (v.slot c).transport (out := u.write m s q r)
      (by simp [Column.write,put,ne]) rt
  have ne : (u.addr s).block ≠ s.loc.block := by
    cases u <;> simp [Column.addr,Column.number,Site.loc]
  have root := v.layout.direct.transport (out := u.write m s q r)
    (by simp [Column.write,put,ne]) rt
  have field (c : Column) :
      Slot (u.write m s q r) (c.addr s) (c.image s (u.update q r)) 0 c.field.ty .live
        (c.value (u.update q r)) := by
    cases u <;> cases c <;> first
      | exact changed
      | exact other _ (by simp [Column.addr,Column.number])
  exact ⟨⟨root,⟨_,(field .plan).present⟩,⟨_,(field .data).present⟩,
      ⟨_,(field .count).present⟩,⟨_,(field .capacity).present⟩⟩,
    field .plan,field .data,field .count,field .capacity⟩

end Theseus.Library.Mini

/-! Transfers affect the destination footprint and the donor object.
The donor's table and elements keep both their identities and bytes. -/
namespace Theseus.Library.Mini.Transfer

def writes (s t : Site) (q : State) (j : Nat) := q.touches s j ∨ t.owns j

theorem borrowed {q r : State} {s t : Site} {j : Nat} (shared : r.plan = q.plan)
    (apart : ∀ j, q.owns s j → ¬r.owns t j) (obj : ∀ j, t.owns j → ¬r.dynamic j)
    (external : ∀ j, r.owns t j → ¬r.plan.owns j) (dyn : r.dynamic j) :
    ¬writes s t q j := by
  rintro ((old|plan)|donor)
  · exact apart j old (.inr dyn)
  · exact external j (.inr dyn) (shared.symm ▸ plan)
  · exact obj j donor dyn

theorem movedFrom {r : State} {t : Site} {j : Nat}
    (own : (State.empty r.plan).touches t j) : r.touches t j := by
  rcases own with ((member | ⟨nz,_⟩ | ⟨_,mem,_⟩) | plan)
  · exact .inl (.inl member)
  · exact (nz rfl).elim
  · cases mem
  · exact .inr plan

theorem before {q r : State} {s t : Site} {j : Nat} (shared : r.plan = q.plan)
    (own : r.touches s j) : q.touches s j ∨ r.touches t j := by
  rcases own with ((member|dyn)|plan)
  · exact .inl (.inl (.inl member))
  · exact .inr (.inl (.inr dyn))
  · exact .inl (.inr (shared ▸ plan))

end Theseus.Library.Mini.Transfer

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
  binding : m.lookup "d15" = .ok (.loc t.loc)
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

/-! The distinct assignment branch destroys the previous destination.
Its new dynamic storage is the exact old donor footprint. -/
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed

variable {m mid out : Memory} {s t : Site} {q r : State} {b : Budget}
  {p : Program} {k : Code} {vs : Stack}

theorem body (link : p = App.program) (target : Ready m s q)
    (donor : Ready m t r) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (shared : r.plan = q.plan) (apart : ∀ j, q.owns s j → ¬r.owns t j)
    (ctx : Context m s q) (look : m.lookup "d15" = .ok (.loc t.loc))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2*q.size + 1 ≤ 2^31) :
    ∃ out, Segment p (.live (Source.assignSteps.map Instr.exec ++ k) vs m)
        (.live k vs out) (releases q.items) ∧
      Reclaim m out (2*q.size+1) (writes s t q) q.dynamic ∧
      Ready out s r ∧ Ready out t (State.empty r.plan) ∧ PlanAt out q.plan (counted b q.items) := by
  let rest := (Source.takeFields ++ Source.assignReset).map Instr.exec ++ k
  have phase : Dispatch s .live rest := fun _ => ordinary _ _
  obtain ⟨mid,run,change,left,budget⟩ :=
    Mini.discard (vs := vs) link target ctx plan legal (.inl rfl) phase room "90:7" "91:7" "91:16"
  have kept (j : Nat) (owned : r.owns t j) : Kept m mid j :=
    fun lt => change.same j lt (fun hit => hit.elim (fun h => apart j h owned)
      (fun h => donor.layout.external j owned (shared.symm ▸ h)))
  have rplan : PlanLayout mid r.plan := shared.symm ▸ budget.layout
  have right := donor.replan rplan kept
  have binding : mid.lookup "d15" = .ok (.loc t.loc) := by
    simp only [Memory.lookup,change.scopes]; exact look
  have access : Access mid s q q.cleared t r :=
    ⟨ctx.keep change (fun _ a => a),left,right.vector,binding,
      fun j own hit => apart j (.inl own) (.inl hit)⟩
  obtain ⟨out,path,effect,l,d⟩ := transfer (p := p) (k := k) (vs := vs) access
  have old : Reclaim m mid (2*q.size+1) (writes s t q) q.dynamic :=
    change.mono (fun _ a => .inl a) (fun _ a => a)
  have new : Reclaim mid out 0 (writes s t q) (fun _ => False) :=
    ⟨effect.scopes,l.plan.runtime,effect.size,effect.retired,effect.dead,fun _ f => f.elim,
      fun j lt outside => effect.same j lt (fun hit => outside
        (hit.imp_left (fun h => .inl (.inl h))))⟩
  refine ⟨out,?_,(old.trans new).mono (fun _ a => a) (fun _ a => .inl a),
    updates (fun j hit => target.layout.external j (.inl hit)) right shared apart effect l d budget⟩
  have result := run.trans path
  rw [List.append_nil] at result
  exact result

theorem branch (link : p = App.program) (target : Ready m s q)
    (donor : Ready m t r) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (shared : r.plan = q.plan) (apart : ∀ j, q.owns s j → ¬r.owns t j)
    (ctx : Context m s q) (look : m.lookup "d15" = .ok (.loc t.loc))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2*q.size + 1 ≤ 2^31) :
    ∃ out, Segment p (.live (.exec (.block Source.assignSteps) :: k) vs m)
        (.live k vs out) (releases q.items) ∧
      Reclaim m out (2*q.size+1) (writes s t q) q.dynamic ∧
      Ready out s r ∧ Ready out t (State.empty r.plan) ∧ PlanAt out q.plan (counted b q.items) := by
  obtain ⟨out,run,change,left,right,budget⟩ := body (k := .leave :: k) (vs := vs)
    link target.enter donor.enter plan.enter legal shared apart ctx.enter look
      (fun m a => ordinary m a) room
  obtain ⟨leave,retired⟩ := change.block (p := p) (k := k) (vs := vs) target.runtime
  refine ⟨_,?_,retired,left.leaveBlock target.runtime,right.leaveBlock target.runtime,
    budget.leaveBlock target.runtime⟩
  have done := run.trans leave
  rw [List.append_nil] at done
  exact Arguments.block.trans done

end Theseus.Library.Mini.Transfer

/-! A method taking a reference can reclaim storage in its body.
Discharging the call frame only retires its private receiver. -/
namespace Theseus.Library.Method.Returning
open Logic Logic.Indexed

variable {m out : Memory} {cls fn name id : String} {a ref : Addr}
  {p : Program} {k : Code} {vs : Stack} {W E : Nat → Prop} {d : Nat}
  {i : Info} {e : Expr} {v : Value} {ty : Ty} {arg : Arg}

theorem reclaimed (h : Reclaim (body cls a (.record id name ref) m) out d W E)
    (rt : m.constantFloor = none) (outside : ¬ W m.blocks.size) :
    Returning m out cls a (.record id name ref) ∧ Reclaim m (restored m out) (d+1) W E := by
  let raw : Memory := ⟨out.blocks,(body cls a .none m).scopes⟩
  have step : Reclaim (body cls a .none m) raw d W E :=
    ⟨rfl,Method.runtime rt,h.size,h.holes,h.dead,h.freed,h.same⟩
  refine ⟨⟨h.scopes,rfl,?_⟩,restored_change (out := raw) step rt⟩
  rw [h.same _ (by simp [body,Memory.enter,frame,Arg.attach]) outside]
  simp [body,Memory.enter,frame,Arg.attach]

theorem returnValue (h : Returning m out cls a arg) (value : Eval p e out v out) :
    To p (.live (.exec (.ret (some e)) :: .leave :: .endCall fn ty :: .barrier :: k) vs out)
      (.live k (v :: vs) (restored m out)) := by
  obtain ⟨empty,pending,back⟩ := h.close
  refine (Arguments.ret value).trans ((Arguments.jumpScope empty).trans ?_)
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs) out.leave) rfl rfl ?_
  rw [← back]
  exact (To.leave pending).trans (Segment.one rfl rfl)

end Theseus.Library.Method.Returning

/-! Compare pointers to complete objects at their bases. Resolve byte
positions at each root, excluding the unrelated one-past case. -/

namespace Theseus.Memory
theorem relative_roots (m : Memory) {i j : Nat} (diff : i ≠ j) {b c : Block}
    (left : m.blocks[i]? = some (some b)) (right : m.blocks[j]? = some (some c))
    (lb : b.position = none) (rc : c.position = none)
    (ld : b.derivedRoot = none) (rd : c.derivedRoot = none)
    {ty : Ty} (tb : b.ty = some ty) (tc : c.ty = some ty) :
    m.relative ⟨i,0⟩ ⟨j,0⟩ = none := by
  simp only [relative,beq_eq_false_iff_ne.mpr diff, Bool.false_eq_true,↓reduceIte]
  conv => lhs; arg 1; whnf
  have h := (Array.getElem?_eq_some_iff.mp left).choose
  obtain ⟨n,size⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m.blocks.size ≠ 0)
  simp only [left]
  conv => lhs; arg 1; arg 1; rw [size]; whnf
  simp [left,ld,lb,tb]
  intro x y atRight
  conv at atRight => lhs; whnf
  simp only [right] at atRight
  conv at atRight => lhs; arg 1; rw [size]; whnf
  simp [right,rd,rc,tc] at atRight
  obtain ⟨rfl,rfl⟩ := atRight
  simp [diff,guard]

end Theseus.Memory

namespace Theseus.Library
open Logic CoreLife

structure Root (m : Memory) (j : Nat) (t : Ty) : Prop where
  storage : ∃ b, m.blocks[j]? = some (some b) ∧ b.position = none ∧
    b.derivedRoot = none ∧ b.ty = some t ∧ 0 < b.size

variable {p : Program} {m : Memory} {x y : Nat} {t : Ty} {l r : Expr} {i : Info}

theorem Root.specified (a : Root m x t) (b : Root m y t) :
    m.unspecifiedEq ⟨x,0⟩ ⟨y,0⟩ = false := by
  obtain ⟨_,left,lp,_,_,lx⟩ := a.storage
  obtain ⟨_,right,rp,_,_,ly⟩ := b.storage
  simp [Memory.unspecifiedEq,Memory.completeExtent,left,right,lp,rp,lx,ly,
    Ne.symm (Nat.ne_of_gt lx),Ne.symm (Nat.ne_of_gt ly)]

theorem Root.compare (a : Root m x t) (b : Root m y t) :
    binaryOp m .bool "!=" (.ptr ⟨x,0⟩) (.ptr ⟨y,0⟩) = .ok (m,boolean (x != y)) := by
  obtain ⟨_,left,lp,ld,lt,lx⟩ := a.storage
  obtain ⟨_,right,rp,rd,rt,ly⟩ := b.storage
  by_cases eq : x = y
  · subst y
    simp [binaryOp,show isAssign "!=" = false by rfl,binaryValue,Memory.relative_self,
      comparison,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · have relative := m.relative_roots eq left right lp rp ld rd lt rt
    have fixed : m.uncertainBaseLayout ⟨x,0⟩ ⟨y,0⟩ = false := by
      simp [Memory.uncertainBaseLayout,left,right,Ne.symm (Nat.ne_of_gt lx),Ne.symm (Nat.ne_of_gt ly)]
    simp [binaryOp,show isAssign "!=" = false by rfl,binaryValue,relative,fixed,bne_iff_ne.mpr eq,
      Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Root.eval_ne (a : Root m x t) (b : Root m y t) (ty : i.ty = .bool)
    (plan : ∀ k vs, outgoing p (.live (.eval (.binary i "!=" l r) :: k) vs m) =
      [.live (.eval l :: .eval r :: .binary i "!=" false :: k) vs m,
       .live (.eval r :: .eval l :: .binary i "!=" true :: k) vs m])
    (left : Eval p l m (.ptr ⟨x,0⟩) m) (right : Eval p r m (.ptr ⟨y,0⟩) m) :
    Eval p (.binary i "!=" l r) m (boolean (x != y)) m := by
  refine Eval.both plan left right ?_ ?_
  · intro k vs
    let s := applyBinary i "!=" false k (.ptr ⟨y,0⟩ :: .ptr ⟨x,0⟩ :: vs) m
    change [s] ++ (if true && m.unspecifiedEq ⟨y,0⟩ ⟨x,0⟩ then
      [.live k (boolean false :: vs) m] else []) = _
    simp [s,applyBinary,operands,ty,b.specified a,a.compare b]
  · intro k vs
    let s := applyBinary i "!=" true k (.ptr ⟨x,0⟩ :: .ptr ⟨y,0⟩ :: vs) m
    change [s] ++ (if true && m.unspecifiedEq ⟨x,0⟩ ⟨y,0⟩ then
      [.live k (boolean false :: vs) m] else []) = _
    simp [s,applyBinary,operands,ty,a.specified b,a.compare b]

end Theseus.Library

/-! Compare complete-object pointers in both evaluation orders. A
self-move skips all writes and still returns the original reference. -/
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed

def arg (t : Site) := Method.Arg.record "d15" cls t.loc
abbrev localAt (m : Memory) (s t : Site) := localMem s (arg t) m
def result (k : Code) : Code :=
  .exec Source.vectorReturn :: .leave :: .endCall assignName ty :: .barrier :: k

variable {m out : Memory} {s t : Site} {q r : State} {b : Budget}
  {p : Program} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

theorem roots (h : Ready m s q) : Root m s.root ty :=
  ⟨_,h.layout.vector.direct.present,rfl,rfl,rfl,Nat.zero_lt_one⟩

theorem context (h : Ready m s q) : Context (localAt m s t) s q := by
  have positive := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  exact ⟨m.blocks.size,rfl,by omega,h.outside,
    by simp [localAt,localMem,arg,Method.frame,Memory.enter,Method.Arg.attach]⟩

theorem readSelf (h : Inside m s q) (pos : String) :
    Eval p (Source.readVar pos "this" (.ptr ty)) m (.ptr s.loc) m := by
  obtain ⟨_,look,load⟩ := h.receiver
  exact Eval.cast (Eval.var look) (by decide) load

theorem start (link : p = App.program) (target : Ready m s q)
    (donor : Ready m t r) (hd : gather order stack = ([.ptr s.loc,.loc t.loc],vs))
    (ordinary : Object.Ordinary k) (space : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i assignName order :: k) stack m)
      (.live (.choose Source.compare.info [.exec (.block Source.assignSteps)] [.exec .skip] ::
        result k) (boolean (s.root != t.root) :: vs) (localAt m s t)) := by
  have dst := target.layout.vector.direct
  have enter := Method.enter_checked (barrier := true) (i := i) (arg := arg t) (cls := cls) (code := Source.assign.body)
    (result := ty) rfl (Source.assign_def link) (ordinary _ _) target.runtime space
    ⟨_,donor.layout.vector.direct.element⟩ dst.mostDerived (dst.checkCall (.inl rfl)) dst.recordName hd
  have left : Ready (localAt m s t) s q := target.body
  have right : Ready (localAt m s t) t r :=
    donor.extend (fun _ lt => Method.prior lt) (Method.runtime target.runtime)
  have look : (localAt m s t).lookup "d15" = .ok (.loc t.loc) := rfl
  have guard : Eval p Source.compare (localAt m s t) (boolean (s.root != t.root)) (localAt m s t) :=
    (roots left).eval_ne (roots right) rfl (fun _ _ => rfl)
      (readSelf ((context target).inside left.vector) "89:9")
      (Object.addressOf (Eval.var look) right.layout.vector.direct.address)
  refine enter.trans (Arguments.seq.trans (Arguments.block.trans ?_))
  refine To.step (u := .live (.eval Source.compare :: .choose Source.compare.info
    [.exec (.block Source.assignSteps)] [.exec .skip] :: result k) vs (localAt m s t)) rfl rfl ?_
  exact guard _ _

theorem finish (target : Ready m s q) (after : Ready out s r)
    (h : Method.Returning m out cls s.loc (arg t)) :
    To p (.live (result k) vs out) (.live k (.loc s.loc :: vs) (Method.restored m out)) := by
  have look : out.lookup "this" = .ok (.loc ⟨m.blocks.size,0⟩) := by
    simp only [Memory.lookup,h.scopes];rfl
  have load : out.load (.loc ⟨m.blocks.size,0⟩) = .ok (.ptr s.loc) := by
    have lt := (Array.getElem?_eq_some_iff.mp target.layout.vector.direct.present).choose
    have nz : m.blocks.size ≠ 0 := by omega
    simp only [Memory.load,Memory.element,Memory.storageAt,nz,h.receiver,↓reduceIte]
    rfl
  have inside : Inside out s r := ⟨after.vector,_,look,load⟩
  exact h.returnValue (Eval.dereference (readSelf inside "100:13") after.layout.vector.direct.designate)

theorem self (link : p = App.program) (target : Ready m s q)
    (hd : gather order stack = ([.ptr s.loc,.loc s.loc],vs))
    (ordinary : Object.Ordinary k) (space : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i assignName order :: k) stack m)
      (.live k (.loc s.loc :: vs) (Method.padded m 1)) := by
  have enter := start (i := i) link target target hd ordinary space
  rw [bne_self_eq_false] at enter
  refine enter.trans ((To.choose (b := false) rfl).trans ((Exec.skip _ _).trans ?_))
  have inside : Ready (localAt m s s) s q := target.body
  let cur := localAt m s s
  have h : Method.Returning m cur cls s.loc (arg s) :=
    ⟨rfl,rfl,by simp [cur,arg,Method.frame,Memory.enter,Method.Arg.attach]⟩
  have back : Method.restored m cur = Method.padded m 1 := by
    simp [Method.restored,cur,Method.frame,Method.Arg.attach,arg,Memory.enter,
      Array.setIfInBounds,Array.set_push,Method.padded,Object.holes]
  rw [← back]
  exact finish target inside h

/-! Move assignment with two independent vectors, including destruction
of the old destination. The source ends empty on the same shared plan. -/
theorem distinct (apart : ∀ j, q.owns s j → ¬r.owns t j) : s.root ≠ t.root := by
  intro eq
  exact apart s.root (.inl (by simp [Site.owns])) (.inl (by simp [Site.owns,eq]))

theorem assign (link : p = App.program) (target : Ready m s q)
    (donor : Ready m t r) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (shared : r.plan = q.plan) (apart : ∀ j, q.owns s j → ¬r.owns t j)
    (hd : gather order stack = ([.ptr s.loc,.loc t.loc],vs))
    (ordinary : Object.Ordinary k) (space : m.blocks.size + 2*q.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.invoke i assignName order :: k) stack m)
        (.live k (.loc s.loc :: vs) out) (releases q.items) ∧
      Reclaim m out (2*q.size+2) (writes s t q) q.dynamic ∧
      Ready out s r ∧ Ready out t (State.empty r.plan) ∧ PlanAt out q.plan (counted b q.items) := by
  have enter := start (i := i) link target donor hd ordinary (by omega)
  rw [bne_iff_ne.mpr (distinct apart)] at enter
  have beginBranch : To p (.live (.invoke i assignName order :: k) stack m)
      (.live (.exec (.block Source.assignSteps) :: result k) vs (localAt m s t)) :=
    enter.trans (To.choose (b := true) rfl)
  have active : Ready (localAt m s t) t r :=
    donor.extend (fun _ lt => Method.prior lt) (Method.runtime target.runtime)
  have current : PlanAt (localAt m s t) q.plan b :=
    plan.transport (fun _ _ lt => Method.prior lt) (Method.runtime target.runtime)
  obtain ⟨out,run,effect,left,right,budget⟩ := branch (vs := vs) (k := result k) link
    target.body active current legal shared apart (context target) rfl (fun m a => ordinary m a)
    (by simp only [localMem,arg,Memory.enter,Method.frame,Method.Arg.attach,
      Array.size_push]; omega)
  have free : ¬writes s t q m.blocks.size :=
    fun hit => hit.elim target.outside (fun own => donor.outside (.inl (.inl own)))
  obtain ⟨frame,change⟩ := Method.Returning.reclaimed effect target.runtime free
  have endCall := finish (p := p) (k := k) (vs := vs) target left frame
  refine ⟨Method.restored m out,?_,change,
    left.restore target.runtime (fun hit => (before shared hit).elim target.outside donor.outside),
    right.restore donor.runtime (fun hit => donor.outside (movedFrom hit)),
    budget.restore target.runtime (fun hit => target.outside (.inr hit))⟩
  have path := beginBranch.trans (run.trans endCall)
  rw [List.append_nil,List.nil_append] at path
  exact path

end Theseus.Library.Mini.Transfer

/-! Assignment frees exactly the destination's former dynamic footprint
and keeps every formerly borrowed donor address valid in the new owner. -/
namespace Theseus.Library.Mini.Transfer

variable {m out : Memory} {s t : Site} {q r : State} {cost : Nat}

theorem expired (target : Ready m s q) (left : Ready out s r)
    (right : Ready out t (State.empty r.plan)) (shared : r.plan = q.plan)
    (step : Reclaim m out cost (writes s t q) q.dynamic) :
    Expired m out q.dynamic := by
  intro j
  constructor
  · rintro ⟨live,dead⟩
    have occupied : Occupied m j := live
    have hit : writes s t q j := by
      apply Classical.byContradiction
      exact fun no => occupied.live ((step.same j occupied.lt no).symm.trans dead)
    rcases hit with (((obj|old)|plan)|src)
    · exact ((left.vector.occupied obj).live dead).elim
    · exact old
    · exact ((left.layout.plan.occupied (shared.symm ▸ plan)).live dead).elim
    · exact ((right.vector.occupied src).live dead).elim
  · intro old
    exact ⟨target.occupied (.inl (.inr old)),step.freed j old⟩

theorem kept (donor : Ready m t r) (shared : r.plan = q.plan)
    (apart : ∀ j, q.owns s j → ¬r.owns t j)
    (step : Reclaim m out cost (writes s t q) q.dynamic)
    {j : Nat} (own : r.dynamic j) : out.blocks[j]? = m.blocks[j]? :=
  step.same _ (donor.present (.inl (.inr own)))
    (borrowed shared apart donor.layout.distinct donor.layout.external own)

end Theseus.Library.Mini.Transfer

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
  LocalReference.referenceScope m sc rest c.aliasId s.loc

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
  simp [named,LocalReference.referenceScope,LocalReference.named,Memory.lookup,List.findSome?,
    List.lookup,beq_eq_false_iff_ne.mpr ids]
  exact look

theorem run (link : p = App.program) (h : Ready m s q) (tmp : Ready m t v)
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

/-! After assignment the temporary no longer owns the table. Scope
cleanup removes the index and the empty object but leaves all storage
published to the receiver live. -/
namespace Theseus.Library.Mini.Transfer.Commit
open Logic Logic.Indexed Theseus.Library.Dynamic

def locals (t : Site) (j i : Nat) := j = i ∨ t.owns i
def touched (t : Site) (j : Nat) (r : Plan) (i : Nat) := locals t j i ∨ r.owns i

variable {p : Program} {m out : Memory} {s t : Site} {q v : State} {r : Plan}
  {b : Budget} {k : Code} {vs : Stack} {sc : Scope} {rest : List Scope}
  {j : Nat} {block : Block}

private theorem scope_effect (rt : m.constantFloor = none)
    (count : m.blocks[j]? = some (some block))
    (delta : Reclaim (released m j) out 2 ((State.empty r).touches t) ((State.empty r).owns t)) :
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

theorem cleanup (link : p = App.program)
    (tmp : Ready m t (State.empty r)) (budget : PlanAt m r b) (legal : b.Legal)
    (scope : Copy.ScopeOf m t j) (free : ¬t.owns j) (external : ¬r.owns j)
    (simple : ScalarExit.Simple block) (nz : j ≠ 0) (count : m.blocks[j]? = some (some block))
    (space : m.blocks.size+2 ≤ 2^31) :
    ∃ out, Segment p (.live (.leave :: k) vs m) (.live (.expire :: k) vs out) [t.entry] ∧
      Reclaim m out 2 (touched t j r) (locals t j) ∧ PlanAt out r b := by
  let tail := Instr.expire :: k
  have order := Copy.actions_live scope count simple.2.2.1 tmp
    (fun eq => free (by rw [eq];simp [Site.owns]))
  have beginScope : To p (.live (.leave :: k) vs m)
      (.live (.destroy "" (.loc ⟨j,0⟩) :: .destroy dtorName (.loc t.loc) :: tail) vs m) := by
    refine Segment.one ?_ rfl
    change [Theseus.State.live (cleanupCode m ++ k) vs m] = _
    simp [cleanupCode,order,tail]
  have leave := ScalarExit.destroy (p := p) (k := .destroy dtorName (.loc t.loc) :: tail)
    (vs := vs) simple nz count
  have kept : Ready (released m j) t (State.empty r) :=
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
  exact ⟨out,beginScope.trans (leave.trans run),scope_effect tmp.runtime count effect,after⟩

end Theseus.Library.Mini.Transfer.Commit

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

theorem finish (link : p = App.program) (h : Ready m s q) (tmp : Ready m t v)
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

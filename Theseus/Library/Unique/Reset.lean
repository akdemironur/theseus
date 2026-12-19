import Theseus.Library.Unique.Calls
import Theseus.Library.Dynamic.Delete

/-! Reset releases the previous target before writing the replacement.
The field is never dereferenced between deletion and assignment. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

variable {p : Program} {m out : Memory} {s : Site} {q r : Point} {j : Nat}
  {e : Expr} {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} {arg : Method.Arg}

theorem dispose_size (m : Memory) (q : Point) : (dispose m q).blocks.size = m.blocks.size := by
  cases q with
  | none => rfl
  | some j => exact Dynamic.released_size _ _

theorem dispose_runtime (rt : m.constantFloor = none) (q : Point) :
    (dispose m q).constantFloor = none := by cases q <;> exact rt

theorem dispose_other (m : Memory) (ne : q ≠ some j) :
    (dispose m q).blocks[j]? = m.blocks[j]? := by
  cases q with
  | none => rfl
  | some l => exact Dynamic.released_other m (fun eq => ne (congrArg some eq.symm))

theorem Target.disposed (h : Target m q) (eq : q = some j) :
    (dispose m q).blocks[j]? = some none := by
  subst q
  obtain ⟨_,a,_⟩ := h
  exact Dynamic.released_at a.present

theorem Target.delete (h : Target m q) (read : Eval p e m (ptr q) m) :
    Eval p (.deleteObj i false e) m .unit (dispose m q) := by
  cases q with
  | none => exact Dynamic.delete_null read
  | some j =>
    obtain ⟨_,a,plain⟩ := h
    exact Dynamic.delete read a plain (fun _ => rfl)

theorem Target.inside (h : Target m q) : Target (localMem s arg m) q :=
  h.transport (fun _ _ lt => Method.prior lt)

theorem Target.dispose_local (h : Target m q) :
    dispose (localMem s arg m) q = localMem s arg (dispose m q) := by
  cases q with
  | none => rfl
  | some j =>
    obtain ⟨_,a,_⟩ := h
    have lt := (Array.getElem?_eq_some_iff.mp a.present).choose
    have lt' : j < m.blocks.size + 1 := by omega
    have lt'' : j < m.blocks.size + 1 + 1 := by omega
    cases arg <;> simp [dispose,Dynamic.released,localMem,Method.frame,Method.Arg.attach,
      Memory.enter,Array.setIfInBounds,Array.set_push,lt,lt',lt'']

theorem Layout.preserve (l : Layout m s) (other : ∀ j, s.ownsBlock j →
    out.blocks[j]? = m.blocks[j]?) : Layout out s := by
  obtain ⟨v,hv⟩ := l.member
  exact ⟨l.nz,l.before,(other _ (.inl rfl)).trans l.header,v,(other _ (.inr rfl)).trans hv⟩

theorem Ready.not_owned (h : Ready m s q) (j : Nat) (own : s.ownsBlock j) :
    q ≠ some j := by
  intro eq
  subst q
  exact h.layout.outside h.target own

theorem Ready.disposed_layout (h : Ready m s q) : Layout (dispose m q) s :=
  h.layout.preserve (fun j own => dispose_other _ (h.not_owned j own))

theorem Ready.disposed_cell (h : Ready m s q) :
    Slot (dispose m q) s.field (s.image q) 0 (.ptr .int) .live (ptr q) :=
  h.cell.transport (dispose_other _ (h.not_owned _ (.inr rfl))) (dispose_runtime h.runtime _)

theorem Ready.padded (h : Ready m s q) (n : Nat) : Ready (Method.padded m n) s q :=
  h.transport h.runtime (fun _ lt _ => Object.holes_at lt n)

theorem release_ready (h : Ready m s q) : Ready (releaseMem m s q) s none :=
  (h.write (r := none) trivial).padded 2

theorem get_ready (h : Ready m s q) : Ready (Method.padded m 1) s q := h.padded 1

theorem adopted_ready (h : Ready m s q) (new : Target m r)
    (ne : ∀ j, q = some j → r ≠ some j) : Ready (set (dispose m q) s q r) s r := by
  have target : Target (dispose m q) r :=
    new.transport (fun j eq _ => dispose_other _ (fun old => ne j old eq))
  let after := set (dispose m q) s q r
  have field : Slot after s.field (s.image r) 0 (.ptr .int) .live (ptr r) :=
    h.disposed_cell.after (ptr_shape r)
  have l := h.disposed_layout
  refine ⟨⟨l.nz,l.before,?_,⟨_,field.present⟩⟩,field,target.transport ?_⟩
  · simp [set,put,Site.field,Ne.symm (Nat.ne_of_lt l.before),l.header]
  intro j eq _
  subst r
  have diff : s.member ≠ j := fun e => l.outside target (.inr e.symm)
  simp [set,put,Site.field,diff]

theorem reset_ready (h : Ready m s q) (new : Target m r)
    (ne : ∀ j, q = some j → r ≠ some j) : Ready (resetMem m s q r) s r :=
  (adopted_ready h new ne).padded 2

theorem after_dispose {W : Nat → Prop} {n : Nat} (h : Target m q)
    (ne : ∀ j, W j → q ≠ some j) (effect : Changes (dispose m q) out n W) :
    Post m out n W q := by
  refine ⟨?_,effect.size.trans (by rw [dispose_size]),?_,?_,?_,?_⟩
  · rw [effect.scopes]
    cases q <;> rfl
  · intro j lt nw diff
    exact (effect.same j (by rw [dispose_size]; exact lt) nw).trans (dispose_other _ diff)
  · rw [← dispose_size m q]
    exact effect.retired
  · exact fun _ eq => effect.dead _ (h.disposed eq)
  · intro j b write present
    exact effect.shape _ b ((dispose_other _ (ne _ write)).trans present)

theorem reset_post (h : Ready m s q) (r : Point) :
    Post m (resetMem m s q r) 2 (· = s.member) q :=
  after_dispose h.target (fun _ eq => h.not_owned _ (.inr eq))
    ((Changes.write (W := (· = s.member)) h.disposed_cell (ptr r) rfl).trans (Changes.holes _ 2 _))

private theorem reset_body (h : Ready m s q) (r : Point) :
    let a := Method.Arg.pointer "d5" (pointAddr r)
    let mid := localMem s a m
    let after := localMem s a (dispose m q)
    Exec p (Source.dispose "22:5" "22:12") mid after ∧
    Exec p (Source.write "23:5" (Source.readVar "23:11" "d5")) after
      (localMem s a (set (dispose m q) s q r)) := by
  intro a mid after
  have name : a.distinct := by change "d5" ≠ "this"; decide
  constructor
  · rw [show after = dispose mid q from h.target.dispose_local.symm]
    exact Exec.discard (h.target.inside.delete ((h.inside name).read "22:12"))
  · have rt := dispose_runtime h.runtime q
    have l : Layout after s := by
      have old := h.disposed_layout
      apply old.preserve
      rintro j (rfl|rfl)
      · exact Method.prior (Nat.lt_trans old.before old.bound)
      · exact Method.prior old.bound
    have inside : Inside after s q :=
      ⟨l.active,Method.slot h.disposed_cell,Method.receiver name
        (by rw [dispose_size]; exact h.nz)⟩
    have rhs : Eval p (Source.readVar "23:11" "d5") after (ptr r) after := by
      rw [point_ptr]
      exact Method.pointer rt
    have write := inside.write "23:5" rhs
    unfold after localMem at write
    rw [Method.put_body h.disposed_cell] at write
    exact write

theorem reset (link : Header.Linked library p) (h : Ready m s q) (r : Point)
    (hd : gather order stack = ([.ptr s.loc,ptr r],vs))
    (phase : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i resetName order :: k) stack m)
      (.live k (.unit :: vs) (resetMem m s q r)) := by
  rw [point_ptr r] at hd
  refine (start (arg := .pointer "d5" (pointAddr r)) (ss := Source.resetBody)
    (result := .void) h rfl (Source.reset_def link) hd phase space trivial).trans ?_
  obtain ⟨del,put⟩ := reset_body (p := p) h r
  exact (del _ _).trans ((put _ _).trans (finish_void (by decide)))

end Theseus.Library.Unique

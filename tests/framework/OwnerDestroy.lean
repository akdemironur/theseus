import B
import Theseus.Framework.Binding
import Theseus.Framework.SelectionMode
import Theseus.Library.DirectDestroy
import Theseus.Library.Unique.Record
import Theseus.Library.Dynamic.Delete

/-! Source-only proof for the generated OwnerCell program. Reuse the
    optional scalar asset, allocation and retirement contracts from Unique.
    The receiver layout, field name and body here are selected from B. -/
namespace OwnerDestroy
open Theseus Theseus.Framework Theseus.Framework.Binding
open Theseus.Logic Theseus.Logic.Indexed Theseus.Library

def dtorB := cpp_select%
  (select Pair.b_declarations (.destructor "OwnerCell") (some "void () noexcept"))
def ptrB := cpp_select% (field Pair.b_declarations "OwnerCell" "ptr")
def dropB : Destructor :=
  ⟨"OwnerCell",ptrB.layout.record,read Pair.b dtorB.key,dtorB.fn,rfl,rfl,rfl,rfl⟩

theorem validB : dropB.In Pair.b 0 1 := ⟨rfl,rfl,rfl,fresh _ _⟩
theorem layoutB :
    dropB.record.fields = [ptrB.field] ∧ ptrB.field.ty = .ptr .int ∧
    ptrB.field.isRef = false ∧ ptrB.slot = 0 := ⟨rfl,rfl,rfl,rfl⟩

def cell (s : Unique.Site) : OneField.Site :=
  ⟨dropB.owner,s.id,ptrB.field.id,s.root,s.member⟩

structure Ready (m : Memory) (s : Unique.Site) (q : Unique.Point) : Prop where
  nz : s.root ≠ 0
  before : s.root < s.member
  header : m.blocks[s.root]? = some (some ((cell s).header .live))
  field : Slot m s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q)
  target : Unique.Target m q

variable {m : Memory} {s : Unique.Site} {q : Unique.Point} {j : Nat}

theorem Ready.bound (h : Ready m s q) : s.member < m.blocks.size :=
  (Array.getElem?_eq_some_iff.mp h.field.present).choose

theorem Ready.outside (h : Ready m s q) (eq : q = some j) : ¬ s.ownsBlock j := by
  subst q
  obtain ⟨b,a,_⟩ := h.target
  rintro (rfl|rfl)
  · cases Option.some.inj (Option.some.inj (h.header.symm.trans a.present))
    cases a.storage
  · cases Option.some.inj (Option.some.inj (h.field.present.symm.trans a.present))
    cases a.storage

abbrev during (m : Memory) (s : Unique.Site) := OneField.ending m (cell s)

theorem Ready.active (h : Ready m s q) :
    Method.Direct (during m s) s.loc ((cell s).header .destroying) dropB.owner := by
  have lt := Nat.lt_trans h.before h.bound
  exact ⟨h.nz,by simp [during,OneField.ending,OneField.replace,cell,Unique.Site.loc,lt],
    Nat.zero_lt_succ 0,rfl,.inr (.inl rfl),rfl,rfl,rfl,h.field.runtime⟩

theorem Ready.retained (h : Ready m s q) : Unique.Target (during m s) q := by
  apply h.target.transport
  intro j eq _
  have ne : s.root ≠ j := fun e => h.outside eq (.inl e.symm)
  simp [during,OneField.ending,OneField.replace,cell,ne]

def dispose (m : Memory) : Unique.Point → Memory
  | none => m
  | some j => Dynamic.released m j

abbrev localFrame (s : Unique.Site) (m : Memory) :=
  Method.body dropB.owner s.loc .none m

private theorem dispose_frame (h : Unique.Target m q) :
    dispose (localFrame s m) q = localFrame s (dispose m q) := by
  cases q with
  | none => rfl
  | some j =>
    have lt := Unique.Target.bound h
    simp [dispose,Dynamic.released,localFrame,Method.body,Method.frame,Method.Arg.attach,
      Memory.enter,Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt]

private theorem delete {p : Program} {e : Expr} {i : Info}
    (h : Unique.Target m q) (read : Eval p e m (Unique.ptr q) m) :
    Eval p (.deleteObj i false e) m .unit (dispose m q) := by
  cases q with
  | none => exact Dynamic.delete_null read
  | some j =>
    obtain ⟨b,a,plain⟩ := h
    exact Dynamic.delete read a plain (fun _ => rfl)

def onlyStmt : Stmt → Option Stmt
  | .seq [.block [stmt]] => some stmt
  | _ => none

def command := (onlyStmt dropB.fn.body).get (by rfl)

theorem Ready.runBody (h : Ready m s q) :
    Exec Pair.b command (localFrame s (during m s))
      (localFrame s (dispose (during m s) q)) := by
  have field : Slot (during m s) s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q) :=
    h.field.transport (by
      simp [during,OneField.ending,OneField.replace,cell,Unique.Site.field,Nat.ne_of_lt h.before])
      h.field.runtime
  have live : Unique.Target (localFrame s (during m s)) q :=
    h.retained.transport (fun _ _ lt => Method.prior lt)
  have read : (localFrame s (during m s)).member (.loc s.loc) ptrB.field.id = .ok (.loc s.field) :=
    h.active.inside.member (f := ⟨ptrB.field.id,false,some s.field,0⟩) rfl rfl
  rw [← dispose_frame h.retained]
  refine Exec.discard (delete live ?_)
  exact eval_read (Eval.member (h.active.self trivial) read) (Method.slot field) (Unique.ptr_readable q)

def after (m : Memory) (s : Unique.Site) (q : Unique.Point) :=
  Method.padded (dispose (during m s) q) 1

def finished (m : Memory) (s : Unique.Site) (q : Unique.Point) :=
  OneField.retired (after m s q) (cell s) (.ptr .int) (Unique.ptr q)

variable {k : Code} {vs : Stack}

private theorem returnVoid :
    To Pair.b (.live (.leave :: .endCall dropB.call.key .void :: .barrier :: k)
        vs (localFrame s m))
      (.live k (.unit :: vs) (Method.padded m 1)) := by
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs)
    (Method.frame dropB.owner s.loc .none m)) rfl rfl ?_
  exact Method.leave.trans (Segment.one rfl rfl)

theorem Ready.invoke (h : Ready m s q) (room : m.blocks.size + 1 ≤ 2^31) :
    Segment Pair.b (.live (.destroy dropB.call.key (.loc s.loc) :: k) vs m)
      (.live (.destroyMembers (.loc s.loc) :: .barrier :: k) vs (after m s q))
      [.entered ⟨s.loc,0,dropB.call.key⟩] := by
  have entry := OneField.enter (s := cell s) (body := dropB.fn.body) (k := k) (vs := vs)
    (validB.voidCall rfl rfl) dropB.nonemptyKey h.nz h.header h.field.runtime room
  refine entry.trans (w := []) ?_
  have form : dropB.fn.body = .seq [.block [command]] := rfl
  rw [form]
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine (h.runBody _ _).trans ((returnVoid (s := s)).trans ?_)
  exact Segment.one rfl rfl

theorem dispose_size (m : Memory) (q : Unique.Point) :
    (dispose m q).blocks.size = m.blocks.size := by
  cases q with
  | none => rfl
  | some _ => exact Dynamic.released_size _ _

theorem during_size (m : Memory) (s : Unique.Site) :
    (during m s).blocks.size = m.blocks.size := by
  simp [during,OneField.ending,OneField.replace]

theorem after_size (m : Memory) (s : Unique.Site) (q : Unique.Point) :
    (after m s q).blocks.size = m.blocks.size + 1 := by
  simp [after,Method.padded,Object.holes_size,dispose_size,during_size]

theorem after_old (lt : j < m.blocks.size) (kept : q ≠ some j) :
    (after m s q).blocks[j]? = (during m s).blocks[j]? := by
  have bound : j < (dispose (during m s) q).blocks.size := by rwa [dispose_size,during_size]
  refine (Object.holes_at bound 1).trans ?_
  cases q with
  | none => rfl
  | some i => exact Dynamic.released_other _ (fun eq => kept (congrArg some eq.symm))

theorem Ready.teardown (h : Ready m s q) :
    To Pair.b (.live (.destroyMembers (.loc s.loc) :: .barrier :: k) vs (after m s q))
      (.live k vs (finished m s q)) := by
  have root : (after m s q).blocks[s.root]? = some (some ((cell s).header .destroying)) :=
    (after_old (Nat.lt_trans h.before h.bound) (fun eq => h.outside eq (.inl rfl))).trans
      h.active.present
  have field : (after m s q).blocks[s.member]? = some (some (s.image q)) := by
    rw [after_old h.bound (fun eq => h.outside eq (.inr rfl))]
    simp only [during,OneField.ending,OneField.replace,cell,
      Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt h.before)]
    exact h.field.present
  refine (OneField.teardown (s := cell s) (t := .ptr .int) (v := Unique.ptr q)
    h.before root field rfl).trans ?_
  exact Segment.one rfl rfl

theorem Ready.retired (h : Ready m s q) : Unique.Destroyed s q m (finished m s q) := by
  have lt := h.bound
  have le := h.before
  have old : ∀ j, ¬ s.ownsBlock j →
      (finished m s q).blocks[j]? = (after m s q).blocks[j]? := by
    intro j ne
    have a : s.root ≠ j := fun e => ne (.inl e.symm)
    have b : s.member ≠ j := fun e => ne (.inr e.symm)
    simp [finished,OneField.retired,OneField.replace,cell,a,b]
  have scopes : (finished m s q).scopes = m.scopes := by cases q <;> rfl
  have runtime : (finished m s q).constantFloor = none := by
    simpa [Memory.constantFloor,scopes] using h.field.runtime
  refine ⟨scopes,runtime,?_,?_,?_,?_⟩
  · simp [finished,OneField.retired,OneField.replace,after_size]
  · rw [old _ (by unfold Unique.Site.ownsBlock; omega)]
    simp only [after,Method.padded,Object.holes,Array.getElem?_push,dispose_size,during_size,↓reduceIte]
  · rintro j (own|allocated)
    · rcases own with rfl|rfl
      · simp [finished,OneField.retired,OneField.replace,cell,after_size,Ne.symm (Nat.ne_of_lt le),
          show s.root < m.blocks.size + 1 by omega]
      · simp [finished,OneField.retired,OneField.replace,cell,after_size,
          show s.member < m.blocks.size + 1 by omega]
    · subst q
      have bound : j < (dispose (during m s) (some j)).blocks.size := by
        rw [dispose_size,during_size]
        exact Unique.Target.bound h.target
      rw [old j (h.outside rfl)]
      obtain ⟨_,allocation,_⟩ := h.retained
      exact (Object.holes_at bound 1).trans (Dynamic.released_at allocation.present)
  · intro j bound ne
    have diff : s.root ≠ j := fun eq => ne (.inl (.inl eq.symm))
    rw [old j (fun own => ne (.inl own)),after_old bound (fun eq => ne (.inr eq))]
    simp [during,OneField.ending,OneField.replace,cell,diff]

theorem destroy (k : Code) (vs : Stack) (h : Ready m s q) (room : m.blocks.size + 1 ≤ 2^31) :
    ∃ out, Segment Pair.b (.live (.destroy dropB.call.key (.loc s.loc) :: k) vs m)
      (.live k vs out) [.entered ⟨s.loc,0,dropB.call.key⟩] ∧ Unique.Destroyed s q m out :=
  ⟨finished m s q,(h.invoke room).trans h.teardown,h.retired⟩

/-- The physical precondition leaves the member value open. Read it by
    agreement with the pointer ticket when applying the indexed rule. -/
structure Supports (m : Memory) (s : Unique.Site) (q : Unique.Point) : Prop where
  nz : s.root ≠ 0
  before : s.root < s.member
  header : m.blocks[s.root]? = some (some ((cell s).header .live))
  member : ∃ v, m.blocks[s.member]? = some (some (s.block v))
  target : Unique.Target m q

theorem Ready.supports (h : Ready m s q) : Supports m s q :=
  ⟨h.nz,h.before,h.header,⟨_,h.field.present⟩,h.target⟩

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

def record (s : Unique.Site) (q : Unique.Point) : Batch :=
  [(ownerKey s.root,.owner .auto (.record dropB.owner) 1),
   (ownerKey s.member,.owner .member ptrB.field.ty 1),
   (cellKey s.field,.cell 0 ptrB.field.ty .live (Unique.ptr q))]

def resources (s : Unique.Site) (h : Unique.Holding) : Batch :=
  record s (Unique.targetOf h) ++ Unique.payload h

variable {γ : GName} {h : Unique.Holding} {out : Memory}

theorem Supports.covers (sup : Supports m s q) : Covers m (record s q) s.ownsBlock := by
  intro key e valid inside
  simp only [record,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  rcases inside with root|member
  · exact .inl (valid.record (name := dropB.owner) root sup.header rfl)
  · obtain ⟨_,present⟩ := sup.member
    exact .inr (valid.single member present rfl)

theorem Supports.read (sup : Supports m s (Unique.targetOf h)) :
    heap γ m ∗ tickets γ (resources s h) ⊢ ⌜Ready m s (Unique.targetOf h)⌝ := by
  simp only [resources,record,List.cons_append,List.nil_append,tickets]
  iintro ⟨H,-,-,X,-⟩
  have ok : heap γ m ∗ ticket γ (cellKey s.field)
      (.cell 0 ptrB.field.ty .live (Unique.ptr (Unique.targetOf h))) ⊢
      ⌜∃ b, Slot m s.field b 0 (.ptr .int) .live (Unique.ptr (Unique.targetOf h))⌝ :=
    Indexed.agreement
  ihave %slot := ok $$ [$H $X]
  ipureintro
  obtain ⟨b,hb⟩ := slot
  obtain ⟨v,hv⟩ := sup.member
  cases Option.some.inj (Option.some.inj (hb.present.symm.trans hv))
  have stored : v = Unique.ptr (Unique.targetOf h) := hb.stored
  subst v
  exact ⟨sup.nz,sup.before,sup.header,hb,sup.target⟩

theorem retire (sup : Supports m s (Unique.targetOf h))
    (gone : Unique.Destroyed s (Unique.targetOf h) m out) :
    heap γ m ∗ tickets γ (resources s h) ⊢ |==> heap γ out := by
  have cover := sup.covers.append (Unique.payload.covers (h := h) sup.target)
  have transfer := heap.exchange (γ := γ) (ys := []) cover (by simp) (by simp) (by simp)
    gone.other gone.runtime
  unfold resources
  iintro H
  imod transfer $$ H with ⟨W,-⟩
  imodintro
  iexact W

theorem destroyRule (γ : GName) (k : Code) (vs : Stack)
    (sup : Supports m s (Unique.targetOf h)) (room : m.blocks.size + 1 ≤ 2^31) :
    Indexed.Rule γ Pair.b (.live (.destroy dropB.call.key (.loc s.loc) :: k) vs m)
      m (tickets γ (resources s h)) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = [.entered ⟨s.loc,0,dropB.call.key⟩] ∧
        Unique.Destroyed s (Unique.targetOf h) m out⌝)) := by
  apply Rule.inspect sup.read
  intro ready
  obtain ⟨out,path,gone⟩ := destroy k vs ready room
  refine Rule.lift (out := out) (exit := .fall) path ?_
  iintro H
  imod retire sup gone $$ H with W
  imodintro
  iframe W
  ipureintro
  exact ⟨rfl,rfl,gone⟩

#print axioms validB
#print axioms layoutB
#print axioms Ready.runBody
#print axioms destroy
#print axioms retire
#print axioms destroyRule
end
end OwnerDestroy

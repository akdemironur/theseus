import WideReplace

namespace OwnerReset.Wide
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed
open Theseus.Framework (Extension)
open OwnerDestroy (dropB)

variable {m : Memory} {s : Site} {q : Unique.Point} {p : Program} {k : Code} {vs : Stack}
  {j n : Nat} {φ : Phase}

def named (m : Memory) : Scope :=
  {names := [(binding.id,(temp m).loc)],owned := [m.blocks.size]}
def scheduled (m : Memory) : Scope :=
  {named m with exits := [(dropB.call.key,.loc (temp m).loc)]}
def installed (m : Memory) (q : Unique.Point) (φ : Phase) : Memory :=
  ⟨((m.blocks.push (some ((temp m).header φ))).push
      (some (temp m).flag)).push (some ((temp m).image q)),scheduled m :: m.scopes⟩
def adopted (m : Memory) (q : Unique.Point) := Method.padded (installed m q .live) 2

theorem adopted_size (m : Memory) (q : Unique.Point) :
    (adopted m q).blocks.size = m.blocks.size + 5 := by
  simp [adopted,installed,Method.padded,Object.holes_size,Nat.add_assoc]

theorem adopted_prior (lt : j < m.blocks.size) :
    (adopted m q).blocks[j]? = m.blocks[j]? := by
  unfold adopted
  rw [show (Method.padded (installed m q .live) 2).blocks =
    Object.holes (installed m q .live).blocks 2 from rfl,Object.holes_at (by simp [installed]; omega)]
  simp [installed,Array.getElem?_push,show j ≠ m.blocks.size+2 by omega,
    show j ≠ m.blocks.size+1 by omega,Nat.ne_of_lt lt]

theorem kept (m : Memory) (q : Unique.Point) (φ : Phase) (n : Nat) :
    let a := Method.padded (installed m q φ) n
    a.blocks[m.blocks.size]? = some (some ((temp m).header φ)) ∧
    a.blocks[m.blocks.size+1]? = some (some (temp m).flag) ∧
    a.blocks[m.blocks.size+2]? = some (some ((temp m).image q)) := by
  dsimp only [Method.padded]
  have size : (installed m q φ).blocks.size = m.blocks.size+3 := by simp [installed]
  refine ⟨(Object.holes_at (by omega) _).trans ?_,(Object.holes_at (by omega) _).trans ?_,
    (Object.holes_at (by omega) _).trans ?_⟩ <;>
      simp only [installed,Array.getElem?_push,Array.size_push,↓reduceIte]
  all_goals repeat' first | rfl | omega | split

theorem current (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (target : Unique.Target m q) : Ready (adopted m q) (temp m) q := by
  obtain ⟨root,tag,field⟩ := kept m q .live 2
  exact ⟨nz,root,⟨Nat.succ_ne_zero _,tag,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
    ⟨Nat.succ_ne_zero _,field,Nat.zero_lt_one,rfl,rfl,rfl,rfl,Unique.ptr_shape q,rt⟩,
    target.transport (fun _ _ lt => adopted_prior lt)⟩

theorem queued (ready : Ready (adopted m q) (temp m) q) :
    To p (.live (.leave :: k) vs (adopted m q))
      (.live (.destroy dropB.call.key (.loc (temp m).loc) :: .expire :: k) vs (adopted m q)) := by
  have active : (adopted m q).blocks[m.blocks.size]? = some (some ((temp m).header .live)) :=
    ready.header
  have same : (Value.loc (temp m).loc == Value.loc ⟨m.blocks.size,0⟩) = true := by
    change (m.blocks.size == m.blocks.size && (0 : Nat) == 0) = true
    simp
  have action : (adopted m q).actions = [(dropB.call.key,.loc (temp m).loc)] := by
    have sc : (adopted m q).scopes = scheduled m :: m.scopes := rfl
    simp only [Memory.actions,sc,scheduled,named,show (temp m).loc.block = m.blocks.size by rfl,
      active,List.filter_cons,List.filter_nil]
    change Memory.interleaveExits [m.blocks.size] [(dropB.call.key,.loc (temp m).loc)] = _
    simp only [Memory.interleaveExits,same,↓reduceIte]
  refine Segment.one ?_ rfl
  change [State.live (cleanupCode (adopted m q) ++ k) vs _] = _
  rw [cleanupCode,action]
  rfl

def destructor (i : Info) (operand : String) : Func :=
  ⟨dropB.call.key,[⟨"this",.ptr (.record cls),false⟩],.void,
    .seq [.block [Replace.delete i (Replace.read operand)]],true⟩

def Drop (p : Program) (i : Info) (operand : String) : Prop :=
  p.funcs.find? (·.name == dropB.call.key) = some (destructor i operand)

def during (m : Memory) (s : Site) := Method.Direct.during m s.loc (s.header .live)

def localFrame (m : Memory) (s : Site) := Method.body cls s.loc .none m

theorem body (h : Ready m s q) (i : Info) (operand : String) :
    Exec p (Replace.delete i (Replace.read operand)) (localFrame (during m s) s)
      (localFrame (Unique.dispose (during m s) q) s) := by
  have active := (direct h).destroying
  have field : Slot (during m s) s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q) :=
    h.field.transport (by
      simp [during,Method.Direct.during,OneField.replace,Site.loc,Site.field,Nat.ne_of_lt h.before])
      h.field.runtime
  have retained : Unique.Target (during m s) q := by
    apply h.target.transport
    intro j hit _
    have ne : s.root ≠ j := fun eq => h.outside hit (.inl eq.symm)
    simp [during,Method.Direct.during,OneField.replace,Site.loc,ne]
  have live : Unique.Target (localFrame (during m s) s) q :=
    retained.transport (fun _ _ lt => Method.prior lt)
  have read : (localFrame (during m s) s).member (.loc s.loc) ptrId = .ok (.loc s.field) :=
    active.inside.member (f := ⟨ptrId,false,some s.field,8⟩) rfl rfl
  have change : Unique.dispose (localFrame (during m s) s) q =
      localFrame (Unique.dispose (during m s) q) s := by
    cases q with
    | none => rfl
    | some j =>
      let ext := (Extension.call cls s.loc .none).thenDo .scope
      exact ext.commute _ j none (Unique.Target.bound retained)
  rw [← change]
  exact Exec.discard (live.delete
    (eval_read (Eval.member (active.self trivial) read) (Method.slot field) (Unique.ptr_readable q)))

theorem ending (m : Memory) (q : Unique.Point) :
    during (adopted m q) (temp m) = Method.padded (installed m q .destroying) 2 := by
  simp [during,Method.Direct.during,OneField.replace,adopted,Method.padded,Object.holes,installed,
    temp,Site.loc,Array.setIfInBounds,Array.set_push,
    show m.blocks.size < m.blocks.size+2 by omega,
    show m.blocks.size < m.blocks.size+3 by omega,
    show m.blocks.size < m.blocks.size+4 by omega,
    show m.blocks.size < m.blocks.size+5 by omega]
  rfl

theorem release (target : Unique.Target m q) :
    Unique.dispose (during (adopted m q) (temp m)) q =
      Method.padded (installed (Unique.dispose m q) q .destroying) 2 := by
  rw [ending]
  cases q with
  | none => rfl
  | some j =>
    have lt := Unique.Target.bound target
    simp [Unique.dispose,Method.padded,Object.holes,installed,scheduled,named,
      Dynamic.released,Array.setIfInBounds,Array.set_push,lt,temp,
      show j < m.blocks.size+1 by omega,show j < m.blocks.size+2 by omega,
      show j < m.blocks.size+3 by omega,show j < m.blocks.size+4 by omega,show j < m.blocks.size+5 by omega]

def spent (m : Memory) := Memory.mk (Object.holes m.blocks 6) (scheduled m :: m.scopes)

theorem teardown (m : Memory) (q : Unique.Point) :
    To p (.live (.destroyMembers (.loc (temp m).loc) :: k) vs
        (Method.padded (installed m q .destroying) 3)) (.live k vs (spent m)) := by
  obtain ⟨root,tag,field⟩ := kept m q .destroying 3
  have shape : TwoFields.Shape ((temp m).header .destroying) m.blocks.size tagId ptrId 0 8 :=
    ⟨(by intro e; cases e),rfl,rfl,rfl,rfl⟩
  have path := TwoFields.teardown (p := p) (k := k) (vs := vs) (t := .int) (u := .ptr .int)
    shape root tag field rfl rfl
  have erased : TwoFields.erase (Method.padded (installed m q .destroying) 3)
      m.blocks.size = spent m := by
    let pre := installed m q .destroying
    have sz : pre.blocks.size = m.blocks.size+3 := by simp [pre,installed]
    have len : (Method.padded pre 3).blocks.size = m.blocks.size+6 := by
      simp [Method.padded,Object.holes_size,sz]
    refine congrArg (fun bs => Memory.mk bs (scheduled m :: m.scopes)) (Array.ext_getElem? ?_)
    intro j
    change (TwoFields.erase (Method.padded pre 3) m.blocks.size).blocks[j]? =
      (Object.holes m.blocks 6)[j]?
    by_cases old : j < m.blocks.size
    · rw [TwoFields.other (by unfold TwoFields.owns; omega),Object.holes_at old]
      refine (Object.holes_at (bs := pre.blocks) (by omega) _).trans ?_
      simp [pre,installed,Array.getElem?_push,show j ≠ m.blocks.size+2 by omega,
        show j ≠ m.blocks.size+1 by omega,Nat.ne_of_lt old]
    by_cases hi : j < m.blocks.size+6
    · rw [show (Object.holes m.blocks 6)[j]? = some none from
        (Changes.holes m 6 (fun _ => False)).retired _ (by omega) (by simp only [Object.holes_size]; omega)]
      by_cases mid : TwoFields.owns m.blocks.size j
      · exact TwoFields.dead (by omega) mid
      rw [TwoFields.other mid]
      exact (Changes.holes pre 3 (fun _ => False)).retired _
        (by unfold TwoFields.owns at mid; omega) (by simp only [Object.holes_size]; omega)
    rw [Array.getElem?_eq_none (by rw [TwoFields.size]; omega),Array.getElem?_eq_none
      (by rw [Object.holes_size]; omega)]
  rwa [erased] at path

theorem expire (m : Memory) :
    To p (.live (.expire :: k) vs (spent m)) (.live k vs (Method.padded m 6)) := by
  have root : (spent m).blocks[m.blocks.size]? = some none := by
    simp [spent,Object.holes,Array.getElem?_push]
  have dead : Memory.retire (spent m).blocks.size (spent m).blocks m.blocks.size = (spent m).blocks := by
    cases (spent m).blocks.size <;> simp [Memory.retire,root]
  have leave : (spent m).leave = Method.padded m 6 := by
    have sc : (spent m).scopes = scheduled m :: m.scopes := rfl
    simp only [Memory.leave,sc,scheduled,named,List.foldl_cons,List.foldl_nil,root,Memory.expire,dead]
    rfl
  rw [← leave]
  exact Segment.one rfl rfl

theorem destroy {i : Info} {operand : String}
    (defn : Drop p i operand) (h : Ready (adopted m q) (temp m) q)
    (target : Unique.Target m q) (room : m.blocks.size + 6 ≤ 2^31) :
    Segment p (.live (.destroy dropB.call.key (.loc (temp m).loc) :: .expire :: k) vs (adopted m q))
      (.live k vs (Method.padded (Unique.dispose m q) 6))
      [.entered ⟨(temp m).loc,0,dropB.call.key⟩] := by
  have entry := (direct h).destroy (name := dropB.call.key) (code := (destructor i operand).body)
    (k := .expire :: k) (vs := vs) rfl rfl rfl dropB.nonemptyKey defn (by rw [adopted_size]; omega)
  refine entry.trans (w := []) ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine (body h i operand _ _).trans ((To.leave rfl).trans ?_)
  let post := Unique.dispose (during (adopted m q) (temp m)) q
  refine To.step (u := .live (.leave :: .barrier :: .drop ::
    .destroyMembers (.loc (temp m).loc) :: .barrier :: .expire :: k) (.unit :: vs)
    (Method.frame cls (temp m).loc .none post)) rfl rfl ?_
  refine Method.leave.trans (To.step rfl rfl (To.step rfl rfl ?_))
  have same : temp (Unique.dispose m q) = temp m := by simp [temp,Unique.dispose_size]
  have levels : Method.padded post 1 =
      Method.padded (installed (Unique.dispose m q) q .destroying) 3 := by
    unfold post
    rw [release target,Method.padded_add]
  change To p (.live (.destroyMembers (.loc (temp m).loc) :: .barrier :: .expire :: k)
    vs (Method.padded post 1)) _
  rw [levels,← same]
  exact (teardown _ _).trans (To.step rfl rfl (expire _))

#print axioms body
#print axioms teardown
#print axioms destroy
end OwnerReset.Wide

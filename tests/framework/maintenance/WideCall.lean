import WidePublish

namespace OwnerReset.Wide
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed
open OwnerDestroy (dropB)
open Theseus.Framework (Extension Occurrence)

variable {m out : Memory} {p : Program} {s : Site} {q : Unique.Point} {k : Code} {vs : Stack}
  {i : Info} {j : Nat} {ss : List Stmt} {l : Labels} {stack : Stack} {order : List Nat}

theorem depth (m : Memory) (s : Site) : (inside m s).blocks.size = m.blocks.size + 2 := by
  simp [inside,replacement,Method.body,Method.frame,Method.Arg.attach,Memory.enter]

structure Access (m : Memory) (s : Site) (next : Memory) : Prop where
  runtime : next.constantFloor = none
  prior : ∀ j : Nat, j < (inside m s).blocks.size → next.blocks[j]? = (inside m s).blocks[j]?
  lookup : next.lookup "this" = .ok (.loc ⟨m.blocks.size,0⟩)

theorem Access.reserved (h : Ready m s q) : Access m s (Wide.reserved (inside m s)) :=
  ⟨Method.runtime (arg := replacement) (cls := cls) (a := s.loc) h.field.runtime,
    fun j lt => by simp [Wide.reserved,Array.getElem?_push,Nat.ne_of_lt lt],rfl⟩

theorem Access.adopted (h : Ready m s q) : Access m s (Wide.adopted (inside m s) q) :=
  ⟨Method.runtime (arg := replacement) (cls := cls) (a := s.loc) h.field.runtime,
    fun _ lt => adopted_prior lt,rfl⟩

theorem Access.read (h : Ready m s q) (a : Access m s out) (pos : String) :
    Eval p (Source.member pos) out (.loc s.field) out ∧
      Slot out s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q) := by
  have old (j : Nat) (lt : j < m.blocks.size) : out.blocks[j]? = m.blocks[j]? :=
    (a.prior j (by rw [depth]; omega)).trans (Method.prior lt)
  have this := (direct h).transport (old _ (Nat.lt_trans h.before h.bound)) a.runtime
  have receiver : out.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) :=
    (a.prior _ (by rw [depth]; omega)).trans (by
      simp [inside,Method.body,Memory.enter,Method.frame,replacement,Method.Arg.attach,
        Array.getElem?_push])
  have load : out.load (.loc ⟨m.blocks.size,0⟩) = .ok (.ptr s.loc) := by
    have nonzero : m.blocks.size ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt h.bound)
    simp only [Memory.load,Memory.element,Memory.storageAt,nonzero,receiver,↓reduceIte]
    rfl
  exact ⟨Eval.member (Eval.dereference (Eval.cast (Eval.var a.lookup) (by decide) load)
    this.designate) (this.member (f := ⟨ptrId,false,some s.field,8⟩) rfl rfl),
    h.field.transport (old _ h.bound) a.runtime⟩

def cleared (m : Memory) (s : Site) (q : Unique.Point) := inside (set m s q none) s

theorem cleared_size (m : Memory) (s : Site) (q : Unique.Point) :
    (cleared m s q).blocks.size = m.blocks.size + 2 := by
  rw [cleared,depth]
  simp [set,put]

theorem held (h : Ready m s q) :
    Unique.Target (cleared m s q) q := by
  apply h.target.transport
  intro j eq lt
  have ne : s.field.block ≠ j := fun e => h.outside eq (.inr (.inl e.symm))
  have bound : j < (set m s q none).blocks.size := by simpa [set,put] using lt
  refine (Method.prior bound).trans ?_
  simp [set,put,ne]

theorem retiring (h : Ready m s q) :
    Ready (adopted (cleared m s q) q) (temp (cleared m s q)) q :=
  current (by rw [cleared_size]; omega) (Method.runtime h.field.runtime) (held h)

def updated (m : Memory) (s : Site) (q : Unique.Point) :=
  set (Unique.dispose m q) s q none

theorem disposal (h : Ready m s q) :
    Unique.dispose (cleared m s q) q = inside (updated m s q) s := by
  cases q with
  | none => rfl
  | some j =>
    have lt : j < (set m s (some j) none).blocks.size := by
      simpa [set,put] using (Unique.Target.bound h.target)
    let ext := (Extension.call cls s.loc replacement).thenDo .scope
    have disjoint : s.field.block ≠ j := fun e => h.outside rfl (.inr (.inl e.symm))
    refine (ext.commute _ _ none lt).trans ?_
    apply congrArg ext.apply
    simp only [Theseus.Framework.overwrite,updated,set,Unique.dispose,
      Dynamic.released,put,Array.setIfInBounds_comm _ _ disjoint]

theorem finish (h : Ready m s q) (rest : List Stmt) :
    To p (.live (.jump .ret :: suffix rest k) (.unit :: vs)
        (Method.padded (Unique.dispose (cleared m s q) q) 6))
      (.live k (.unit :: vs) (output m s q none 8)) := by
  rw [disposal h]
  let home := Method.padded (Method.frame cls s.loc replacement (updated m s q)) 6
  refine (skipRest rest home).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs) home) rfl rfl ?_
  have empty : home.actions = [] := by
    have none : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [home,Memory.actions,Method.padded,Method.frame,Method.scope,none]
  refine (To.leave empty).trans ?_
  rw [show home.leave = output m s q none 8 from releaseFrame _ ⟨s.id,s.root,s.member⟩ 6]
  exact Segment.one rfl rfl

theorem returning :
    To p (.live (.exec (.ret none) :: .leave :: k) vs m)
      (.live (.leave :: .jump .ret :: k) (.unit :: vs) m) :=
  To.step rfl rfl (Segment.one rfl rfl)

theorem event (m : Memory) (s : Site) (q : Unique.Point) :
    (temp (cleared m s q)).loc = ⟨m.blocks.size + 2,0⟩ := by
  simp [temp,Site.loc,cleared_size]

namespace Checked
theorem nullTest (l : Labels) (h : Ready m s q) :
    Eval p l.test (inside m s) (boolean true) (inside m s) := by
  have same : (inside m s).unspecifiedEq .null .null = false := by
    unfold Memory.unspecifiedEq
    cases (inside m s).completeExtent Addr.null.block <;> simp
  exact Eval.pointer_compare (fun _ _ => rfl) (Method.pointer h.field.runtime)
    (Source.evalNull l.nullAt) same same rfl

theorem enterNull (src : Checked p l ss)
    (h : Ready m s q) (args : gather order stack = ([.ptr s.loc,.ptr .null],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i reset.key order :: k) stack m)
      (.live (.exec l.decl :: .exec l.store :: .exec (.ret none) :: .leave ::
        suffix ss k) vs (inside m s).enter) := by
  have this := direct h
  refine (Method.enter_checked (arg := replacement) rfl src.lookupReset (ordinary _ _)
    this.runtime room trivial this.mostDerived (this.checkCall (.inl rfl)) this.recordName
    args).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine To.step (u := .live (.eval l.test ::
    .choose l.test.info [.exec l.branch] [.exec .skip] :: suffix ss k)
      vs (inside m s)) rfl rfl ?_
  exact (nullTest l h _ _).trans (To.step rfl rfl Arguments.block)

theorem allocate (h : Ready m s q) (room : m.blocks.size + 3 ≤ 2^31) :
    To p (.live (.exec l.decl :: k) vs (inside m s).enter)
      (.live (.construct l.construction adopt.key [0] :: l.initCode (inside m s) k)
        (Unique.ptr q :: vs) (reserved (inside m s))) := by
  let mem := inside m s
  have start : mem.enter.reserveLocal binding = .ok (reserved mem,(temp mem).loc) := by
    have limit : ¬2147483648 ≤ mem.blocks.size := by unfold mem; rw [depth]; omega
    simp [Memory.reserveLocal,Memory.reserve,Memory.enter,limit]
    rfl
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.construct l.construction adopt.key [l.arg]) ::
      l.initCode mem k) vs (reserved mem)) ?_ rfl ?_
  · change [startLocal binding (.construct l.construction adopt.key [l.arg]) k vs mem.enter] = _
    simp only [startLocal,start]
    rfl
  obtain ⟨access,field⟩ := (Access.reserved h).read (p := p) h l.readAt
  have read : Eval p l.arg (reserved mem) (Unique.ptr q) (reserved mem) :=
    eval_read access field (Unique.ptr_readable q)
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | construct => exact read _ _
  | ctorOrder _ _ order =>
    have mem := mem_permutations_iff.mpr order
    change _ ∈ [[(l.arg,0)]] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact read _ _

theorem writeField (h : Ready m s q) :
    Exec p l.store (adopted (inside m s) q)
      (adopted (inside (set m s q none) s) q) := by
  obtain ⟨lhs,field⟩ := (Access.adopted h).read (p := p) h l.memberAt
  have step := eval_assign (i := Source.info l.memberAt (.ptr .int) .lvalue)
    (Source.evalNull l.assignAt) lhs field
  have lt : s.field.block < (inside m s).blocks.size := by
    rw [depth]
    exact Nat.lt_add_right _ h.bound
  have keep : put (adopted (inside m s) q) s.field (s.image q) (Unique.ptr none) =
      adopted (inside (set m s q none) s) q := by
    unfold set inside
    rw [← Method.put_body h.field]
    unfold inside at lt
    generalize Method.body cls s.loc replacement m = base at lt ⊢
    have same : temp (put base s.field (s.image q) (Unique.ptr none)) = temp base := by
      simp [temp,put]
    simp only [adopted,installed,scheduled,named,same]
    simp [put,Method.padded,Object.holes,Array.setIfInBounds,Array.set_push,lt,
      show s.field.block < base.blocks.size + 1 by omega,
      show s.field.block < base.blocks.size + 1 + 1 by omega,
      show s.field.block < base.blocks.size + 1 + 1 + 1 by omega,
      show s.field.block < base.blocks.size + 1 + 1 + 1 + 1 by omega,
      show s.field.block < base.blocks.size + 5 by omega]
  rw [keep] at step
  exact Exec.discard step


theorem pending (src : Checked p l ss) (h : Ready m s q)
    (args : gather order stack = ([.ptr s.loc,.ptr .null],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 8 ≤ 2^31) :
    To p (.live (.invoke i reset.key order :: k) stack m)
      (.live (.destroy dropB.call.key (.loc (temp (cleared m s q)).loc) ::
        .expire :: .jump .ret :: suffix ss k) (.unit :: vs) (adopted (cleared m s q) q)) := by
  refine (src.enterNull h args ordinary (by omega)).trans ?_
  refine (allocate (l := l) h (by omega)).trans ?_
  refine (Init.construct src (by rw [depth]; omega) (Method.runtime h.field.runtime)
    (by rw [depth]; omega)).trans ?_
  exact (writeField (l := l) h _ _).trans (returning.trans (queued (retiring h)))


theorem path {del : Info} {operand : String} (src : Checked p l ss)
    (drop : Drop p del operand) (h : Ready m s q)
    (args : gather order stack = ([.ptr s.loc,.ptr .null],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 8 ≤ 2^31) :
    Segment p (.live (.invoke i reset.key order :: k) stack m)
      (.live k (.unit :: vs) (output m s q none 8)) (Replay.word m) := by
  unfold Replay.word
  rw [← event m s q]
  refine (src.pending h args ordinary room).trans ?_
  exact (destroy drop (retiring h) (held h) (by rw [cleared_size]; omega)).trans (finish h ss)

theorem nullArm {del : Info} {operand : String} (src : Checked p l ss) (drop : Drop p del operand)
    (a : Args) (sup : inputs a) : Transfer a p none 8 (Replay.word a.m) := by
  intro γ i order stack vs k args ordinary room
  apply liftReplacement (y := none) sup trivial
  intro h
  exact src.path drop h args ordinary room

theorem oldCostRejected {del : Info} {operand : String} (src : Checked p l ss)
    (drop : Drop p del operand) (h : Ready m s q)
    (args : gather order stack = ([.ptr s.loc,.ptr .null],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 8 ≤ 2^31) :
    ∃ out, Segment p (.live (.invoke i reset.key order :: k) stack m)
       (.live k (.unit :: vs) out) (Replay.word m) ∧
       Unique.Post m out 8 (· = s.member) q ∧ ¬Unique.Post m out 7 (· = s.member) q := by
  have post := effect h none 8
  refine ⟨_,src.path drop h args ordinary room,post,?_⟩
  intro wrong
  have := post.size
  have := wrong.size
  omega

#print axioms pending
#print axioms path
#print axioms nullArm
#print axioms oldCostRejected
end Checked
end OwnerReset.Wide

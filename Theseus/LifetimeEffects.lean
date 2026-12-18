import Theseus.LexicalCleanup
import Theseus.LifetimeProtocol
import Theseus.LifetimeGraphEdit

/-! A small effect language for executing destructor bodies. The address of the
shared scalar is an invariant of the surrounding machine state. Programs use
an ordinary variable name and can neither mention an address nor change the
lifetime of a protected record. -/
namespace Theseus.Lifetime

structure Effect where
  put : Option Int := none
  call : Bool := false
  caught : Bool := false
  deriving DecidableEq, Repr, Inhabited

private def lhs : Info := ⟨.int, .lvalue, "g"⟩
private def rhs : Info := ⟨.int, .prvalue, "integer"⟩
private def unitInfo : Info := ⟨.void, .prvalue, "effect"⟩

private def store (n : Int) : Stmt :=
  .eval (.binary lhs "=" (.var lhs "g") (.lit rhs n))

def helper : Func := ⟨"write", [], .void, store 1, false⟩

private def putStmt : Option Int → Stmt
  | none => .skip
  | some n => store n

private def callStmt (call : Bool) : Stmt :=
  if call then .eval (.call unitInfo helper.name []) else .skip

private def localCatch (caught : Bool) : Stmt :=
  if caught then
    .attempt (.eval (.raise unitInfo (some (.lit rhs 1)))) [(none, store 2)]
  else .skip

/-- The catch is inside the user's block. The surrounding continuation can
already contain a suspended exception. -/
def effects (e : Effect) : Stmt :=
  .block [putStmt e.put, callStmt e.call, localCatch e.caught]

/-- The scalar is writable. No preexisting cell contents are required. -/
structure Shared (g : Addr) (m : Memory) : Prop where
  nonnull : g.block ≠ 0
  index : g.index = 0
  present : ∃ b, m.blocks[g.block]? = some (some b) ∧ b.phase = .live ∧
    b.scalarPrefix = none ∧ b.size = 1

/-- The writable scalar survives. Every other previously present block is
unchanged, including the active receiver and any suspended exception.
The record ownership graph stays valid whenever it was valid on entry. -/
structure Frame (g : Addr) (m out : Memory) : Prop where
  keep : ∀ j, j ≠ g.block → ∀ b, m.blocks[j]? = some (some b) →
    out.blocks[j]? = some (some b)
  shared : Shared g out
  grows : m.blocks.size ≤ out.blocks.size
  heap : Heap m → Heap out

def framed (g : Addr) (m : Memory) (s : State) : Prop :=
  ∃ k vs out, s = .live k vs out ∧ Frame g m out ∧ Plain s

variable {g : Addr} {m out start : Memory} {p : Program} {k : Code} {vs : Stack}

theorem Frame.refl (h : Shared g m) : Frame g m m :=
  ⟨fun _ _ _ present => present, h, Nat.le_refl _, id⟩

theorem Frame.trans (f : Frame g start m) (h : Frame g m out) : Frame g start out :=
  ⟨fun j away b present => h.keep j away b (f.keep j away b present),
    h.shared, Nat.le_trans f.grows h.grows, h.heap ∘ f.heap⟩

theorem Frame.rescope (f : Frame g start m) (scopes : List Scope) :
    Frame g start {m with scopes} :=
  ⟨f.keep, ⟨f.shared.nonnull, f.shared.index, f.shared.present⟩, f.grows,
    fun h => (f.heap h).scopes rfl⟩

private theorem store_frame (h : Shared g m) (ordinary : m.inConstant = false) (n : Int) :
    ∃ out, binaryOp m .int "=" (.loc g) (literal rhs n) = .ok (out, .loc g) ∧
      Frame g m out ∧ out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size ∧
      ∀ j, j ≠ g.block → Lexical.Away j m out := by
  obtain ⟨b, slot, live, plain, one⟩ := h.present
  have inbounds := (Array.getElem?_eq_some_iff.mp slot).choose
  have floor : m.constantFloor = none := by simpa [Memory.inConstant] using ordinary
  let written := {b with cells := b.cells.insert g.index (literal rhs n)}
  refine ⟨{m with blocks := m.blocks.setIfInBounds g.block (some written)}, ?_,
    ⟨?_, ⟨h.nonnull, h.index, written, ?_, live, plain, one⟩, ?_, ?_⟩, rfl, ?_, fun _ ne => .set (Ne.symm ne)⟩
  · have canWrite : m.modifiable (.loc g) = .ok () := by
      simp [Memory.modifiable, floor]; rfl
    have addr : m.element g = .ok b := by
      simp [Memory.element, Memory.storageAt, h.nonnull, slot, h.index, one]
    have ok : Memory.accessFault b g.index = none := by
      simp [Memory.accessFault, Memory.cellPhase, plain, live]
    simp only [binaryOp, show isAssign "=" = true from rfl, canWrite, ite_true, beq_self_eq_true,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Memory.write, addr, ok]
    rfl
  · intro j away c present
    simpa [Ne.symm away] using present
  · simp [inbounds]
  · simp
  · exact fun heap => heap.set slot (c := written) rfl (by constructor <;> rfl)
  · simp

def caughtBlock : Block :=
  {storage := .exception, size := 1, ty := some .int, fill := .uninit,
   cells := Std.TreeMap.ofList [(0, Value.num 1)]}

def raisedStore (m : Memory) : Memory :=
  {m with blocks := m.blocks.push (some caughtBlock)}

def caughtEx (m : Memory) : ExceptionObject := ⟨.int, .loc ⟨m.blocks.size, 0⟩⟩

theorem allocate_exception (room : m.blocks.size < 2^31) :
    m.newException .int (.num 1) = .ok (raisedStore m, (caughtEx m).loc) := by
  simp [Memory.newException, Memory.reserve, Nat.not_le.mpr room,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact ⟨rfl, rfl⟩

theorem raised_frame (h : Shared g m) : Frame g m (raisedStore m) := by
  have keep (j : Nat) (b : Block) (present : m.blocks[j]? = some (some b)) :
      (raisedStore m).blocks[j]? = some (some b) := by
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    simpa [raisedStore, Array.getElem?_push, Nat.ne_of_lt lt] using present
  obtain ⟨b, slot, rest⟩ := h.present
  exact ⟨fun j _ => keep j, ⟨h.nonnull, h.index, b, keep _ _ slot, rest⟩, by simp [raisedStore],
    fun heap => heap.push (b := caughtBlock) rfl (by simp [IsRecord, caughtBlock])⟩

private theorem release_frame (h : Shared g m) (f : Frame g m out)
    (fresh : out.blocks[m.blocks.size]? = some (some caughtBlock)) :
    ∃ final, HandlerExit (caughtEx m) k vs out (.live k vs final) ∧
      Frame g m final ∧ final.scopes = out.scopes ∧ final.blocks.size = out.blocks.size ∧
      ∀ j, j < m.blocks.size → Lexical.Away j out final := by
  by_cases active : Held (caughtEx m) k
  · exact ⟨out, .retain active, f, rfl, rfl, fun _ _ => .idle⟩
  have hd : exceptionDtor out (caughtEx m) = none := by
    simp [exceptionDtor, caughtEx, fresh, caughtBlock]
  have eq : out.endException (caughtEx m).loc =
      {out with blocks := out.blocks.setIfInBounds m.blocks.size none} := by
    have lt := (Array.getElem?_eq_some_iff.mp fresh).choose
    have pos : 0 < out.blocks.size := by omega
    have retired : Memory.retire out.blocks.size out.blocks m.blocks.size =
        out.blocks.setIfInBounds m.blocks.size none := by
      generalize h : out.blocks.size = n at pos ⊢
      cases n with
      | zero => contradiction
      | succ n => rw [Memory.retire, fresh]; rfl
    simp only [Memory.endException, caughtEx, fresh, Memory.expire, retired]; rfl
  refine ⟨_, .scalar active hd, ?_, ?_, ?_, ?_⟩
  · rw [eq]
    obtain ⟨b, slot, rest⟩ := f.shared.present
    have away : m.blocks.size ≠ g.block := by
      obtain ⟨_, bslot, _⟩ := h.present
      exact Ne.symm (Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp bslot).choose)
    refine ⟨?_, ⟨f.shared.nonnull, f.shared.index, b, ?_, rest⟩, by simpa using f.grows,
      fun heap => (f.heap heap).clear fresh rfl (by simp [IsRecord, caughtBlock])⟩
    · intro j other b hb
      have lt := (Array.getElem?_eq_some_iff.mp hb).choose
      simpa [Ne.symm (Nat.ne_of_lt lt)] using f.keep j other b hb
    · simpa [away] using slot
  · rw [eq]
  · simp [eq]
  · rw [eq]
    exact fun _ lt => .set (Nat.ne_of_gt lt)

private def separate (j : Nat) : State → State → Prop
  | .live _ _ before, .live _ _ after => Lexical.Away j before after
  | _, _ => False

/-- Each internal step is an admissible edit in any lexical history
tracking an older block distinct from the shared scalar. -/
private def interior (p : Program) (g : Addr) (start : Memory) (s : State) : Prop :=
  framed g start s ∧ ∀ j, j ≠ g.block → j < start.blocks.size →
    ∀ t, Step p .fixed s t → separate j s t

private theorem before {t last : State} (f : Frame g start m)
    (st : Step p .fixed (.live k vs m) t)
    (rest : Path p (interior p g start) t [] last)
    (single : Single (.live k vs m) := by rfl)
    (silent : RollbackTrace.observe (.live k vs m) t = [] := by rfl)
    (plain : Plain (.live k vs m) := by intro t h; exact h)
    (away : ∀ j, j ≠ g.block → j < start.blocks.size → separate j (.live k vs m) t :=
      by intro j _ _; exact Lexical.Away.idle) :
    Path p (interior p g start) (.live k vs m) [] last := by
  simpa only [silent, List.nil_append] using
    Path.cons (good := interior p g start)
      ⟨⟨_, _, _, rfl, f, plain⟩, fun j ne lt _ step => fixed_deterministic st step ▸ away j ne lt⟩
      st single rest

private theorem later {s t : State} (f : Frame g start m)
    (rest : Path p (interior p g m) s [] t) : Path p (interior p g start) s [] t :=
  rest.mono (by
    rintro _ ⟨⟨_, _, _, rfl, frame, plain⟩, away⟩
    exact ⟨⟨_, _, _, rfl, f.trans frame, plain⟩,
      fun j ne lt => away j ne (Nat.lt_of_lt_of_le lt f.grows)⟩)

private theorem store_run (n : Int) (k : Code) (vs : Stack)
    (h : Shared g m) (lookup : m.lookup "g" = .ok (.loc g))
    (ordinary : m.inConstant = false) :
    ∃ out, Path p (interior p g m) (.live (.exec (store n) :: k) vs m) [] (.live k vs out) ∧
      Frame g m out ∧ out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size := by
  obtain ⟨out, write, changed, scopes, size, away⟩ := store_frame h ordinary n
  have f := Frame.refl h
  refine ⟨out, ?_, changed, scopes, size⟩
  refine before f .discard ?_
  refine before f (.binary (.assignment (by decide) (by decide) rfl)) ?_
  refine before f .lit ?_
  have found (k : Code) (vs : Stack) : readVar lhs "g" k vs m = .live k (.loc g :: vs) m := by
    simp only [readVar, lookup, Bind.bind, Except.bind]; rfl
  refine before f .var ?_ (away := by rw [found]; exact fun _ _ _ => Lexical.Away.idle)
  rw [found]
  exact before f (.applyBinary (.ok rfl write)) (before changed .drop .refl)
    (away := fun j ne _ => away j ne)

private theorem put_run (n : Option Int) (k : Code) (vs : Stack)
    (h : Shared g m) (lookup : m.lookup "g" = .ok (.loc g))
    (ordinary : m.inConstant = false) :
    ∃ out, Path p (interior p g m) (.live (.exec (putStmt n) :: k) vs m) [] (.live k vs out) ∧
      Frame g m out ∧ out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size := by
  cases n with
  | none => exact ⟨m, before (Frame.refl h) .skip .refl, .refl h, rfl, rfl⟩
  | some n => exact store_run n k vs h lookup ordinary

private theorem launch_helper (k : Code) (vs : Stack)
    (ordinary : m.inConstant = false) (fn : p.funcs.find? (·.name == helper.name) = some helper) :
    invoke p unitInfo helper.name [] k vs m =
      .live (.exec helper.body :: .endCall helper.name .void :: k) vs m.enter := by
  have free : isMethod p helper.name = false := by
    simp [isMethod, fn, show isVirtual helper.name = false from rfl]
    rfl
  simp only [invoke, free, gather, enterFunction, fn, ordinary, Bool.false_and,
    Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

private theorem exit_scope (k : Code) (vs : Stack) (f : Frame g start m)
    (scopes : m.scopes = {} :: ss) :
    Path p (interior p g start) (.live (.leave :: k) vs m) [] (.live k vs {m with scopes := ss}) := by
  have empty : cleanupCode m = [.expire] := by
    rw [cleanupCode, Memory.actions, scopes]; rfl
  have pop : m.leave = {m with scopes := ss} := by
    rw [Memory.leave, scopes]; rfl
  refine before f .leave ?_
  rw [empty]
  refine before f .expire ?_ (away := ?_)
  · rw [pop]
    exact .refl
  · rw [pop]
    exact fun _ _ _ => Lexical.Away.pop scopes (by simp)

private theorem call_run (call : Bool) (k : Code) (vs : Stack)
    (h : Shared g m) (lookup : m.lookup "g" = .ok (.loc g))
    (ordinary : m.inConstant = false) (fn : p.funcs.find? (·.name == helper.name) = some helper) :
    ∃ out, Path p (interior p g m) (.live (.exec (callStmt call) :: k) vs m) [] (.live k vs out) ∧
      Frame g m out ∧ out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size := by
  have f := Frame.refl h
  cases call with
  | false => exact ⟨m, before f .skip .refl, f, rfl, rfl⟩
  | true =>
    have enter : Frame g m m.enter := f.rescope _
    obtain ⟨out, run, changed, scopes, size⟩ := store_run (p := p) 1
      (.endCall helper.name .void :: .drop :: k) vs enter.shared lookup ordinary
    have frame := enter.trans changed
    refine ⟨{out with scopes := m.scopes}, ?_, frame.rescope _, rfl, size⟩
    refine before f .discard ?_
    refine before f .call ?_
    refine before f (.invoke rfl) ?_ (away := by
      simp only [List.zipIdx_nil, List.map_nil, launch_helper _ _ ordinary fn]
      exact fun _ _ _ => Lexical.Away.push)
    change Path _ _ (invoke p unitInfo helper.name [] (.drop :: k) vs m) _ _
    rw [launch_helper _ _ ordinary fn]
    refine (later enter run).trans ?_
    refine before frame .fall ?_
    refine (exit_scope (.drop :: k) (.unit :: vs) frame scopes).trans ?_
    exact before (frame.rescope _) .drop .refl

/-- A matching local handler intercepts the throw even when an older
exception is pending anywhere in the outer continuation. -/
private theorem catch_run (caught : Bool) (k : Code) (vs : Stack)
    (h : Shared g m) (lookup : m.lookup "g" = .ok (.loc g))
    (ordinary : m.inConstant = false) (room : m.blocks.size < 2^31) :
    ∃ out, Path p (interior p g m) (.live (.exec (localCatch caught) :: k) vs m) [] (.live k vs out) ∧
      Frame g m out ∧ out.scopes = m.scopes ∧ out.blocks.size ≤ m.blocks.size + 1 := by
  have f := Frame.refl h
  cases caught with
  | false => exact ⟨m, before f .skip .refl, f, rfl, by omega⟩
  | true =>
    have raised := raised_frame h
    have enter : Frame g m (raisedStore m).enter := raised.rescope _
    obtain ⟨out, run, changed, scopes, size⟩ := store_run (p := p) 2
      (.leave :: .endCatch (caughtEx m) :: k) vs enter.shared lookup ordinary
    have frame := enter.trans changed
    have fresh : out.blocks[m.blocks.size]? = some (some caughtBlock) := by
      obtain ⟨_, slot, _⟩ := h.present
      apply changed.keep _ (Ne.symm (Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp slot).choose))
      simp [Memory.enter, raisedStore]
    obtain ⟨final, step, finished, scopeEq, sizeEq, away⟩ :=
      release_frame (k := k) (vs := vs) h (frame.rescope m.scopes) fresh
    refine ⟨final, ?_, finished, scopeEq, ?_⟩
    · refine before f .attempt ?_
      refine before f .discard ?_
      refine before f .raise ?_
      refine before f .lit ?_
      have thrown : ThrowValue unitInfo
          (.drop :: .handler [(none, store 2)] vs :: k) m .int (.num 1 :: vs)
          (.live (.propagate (caughtEx m) :: .drop :: .handler [(none, store 2)] vs :: k)
            vs (raisedStore m)) :=
        .scalar ordinary (by simp) (allocate_exception room)
      refine before f (.throwValue thrown (exceptionEntry_iff.mpr rfl)) ?_
        (away := by
          intro j _ _
          simp only [separate, raisedStore, Array.push_eq_append]
          exact .append)
      refine before raised (.catchException (x := none) (body := store 2) (rest := k)
        (saved := vs) rfl) ?_ (away := fun _ _ _ => Lexical.Away.push)
      refine (later enter run).trans ?_
      refine (exit_scope (.endCatch (caughtEx m) :: k) vs frame scopes).trans ?_
      exact before (frame.rescope _) (.endCatch step) .refl (away := fun j _ => away j)
    · simpa [Memory.enter, raisedStore, size] using Nat.le_of_eq sizeEq

private theorem effects_internal (e : Effect) (k : Code) (vs : Stack) (h : Shared g m)
    (lookup : m.lookup "g" = .ok (.loc g)) (ordinary : m.inConstant = false)
    (room : m.blocks.size < 2^31) (fn : p.funcs.find? (·.name == helper.name) = some helper) :
    ∃ out, Path p (interior p g m) (.live (.exec (effects e) :: k) vs m) [] (.live k vs out) ∧
      Frame g m out ∧ out.scopes = m.scopes ∧ out.blocks.size ≤ m.blocks.size + 1 := by
  have f := Frame.refl h
  have enter : Frame g m m.enter := f.rescope _
  have access {t : Memory} (same : t.scopes = m.enter.scopes) :
      t.lookup "g" = .ok (.loc g) ∧ t.inConstant = false := by
    have lookup' : m.enter.lookup "g" = .ok (.loc g) := lookup
    have ordinary' : m.enter.inConstant = false := ordinary
    simpa only [Memory.lookup, Memory.inConstant, Memory.constantFloor, same] using
      And.intro lookup' ordinary'
  obtain ⟨a, first, fa, sa, za⟩ := put_run (p := p) e.put
    (.exec (callStmt e.call) :: .exec (localCatch e.caught) :: .leave :: k)
    vs enter.shared lookup ordinary
  obtain ⟨b, second, fb, sb, zb⟩ := call_run e.call (.exec (localCatch e.caught) :: .leave :: k)
    vs fa.shared (access sa).1 (access sa).2 fn
  have room' : b.blocks.size < 2^31 := by rw [zb, za]; exact room
  obtain ⟨c, third, fc, sc, zc⟩ := catch_run (p := p) e.caught (.leave :: k) vs fb.shared
    (access (sb.trans sa)).1 (access (sb.trans sa)).2 room'
  have done := ((enter.trans fa).trans fb).trans fc
  refine ⟨{c with scopes := m.scopes}, ?_, done.rescope _, rfl, ?_⟩
  · refine before f .block ?_ (away := fun _ _ _ => Lexical.Away.push)
    exact (later enter first).trans ((later (enter.trans fa) second).trans
      ((later ((enter.trans fa).trans fb) third).trans
        (exit_scope k vs done (sc.trans (sb.trans sa)))))
  · rw [zb, za] at zc
    exact zc

private def Tracked (p : Program) (mode : Policy) (key : ClassKey) (first : Lexical.Point)
    (es : List Lexical.Event) : State → Prop
  | .live code stack mem => Lexical.History p mode key first es ⟨code, stack, mem⟩
  | .final _ => False

private theorem track {s t : State} {w : List RollbackTrace.Event}
    {mode : Policy} {key : ClassKey} {first : Lexical.Point} {es : List Lexical.Event}
    (path : Path p (interior p g m) s w t)
    (apart : key.addr.block ≠ g.block) (old : key.addr.block < m.blocks.size)
    (hist : Tracked p mode key first es s) : Tracked p mode key first es t := by
  induction path with
  | refl => exact hist
  | @cons s u _ _ good st _ _ ih =>
    apply ih
    have edit := good.2 _ apart old _ st
    cases s with
    | final => contradiction
    | live k vs a =>
      cases u with
      | final => contradiction
      | live k' vs' b =>
        exact Lexical.History.other (x := ⟨k, vs, a⟩) (y := ⟨k', vs', b⟩)
          hist (step_sound (step_complete st).choose_spec) edit

/-- Each step in the block extends a lexical history with the same
lifetime events. The tracked declaration may be between two lifetimes. -/
theorem effects_history (e : Effect) (k : Code) (vs : Stack) (h : Shared g m)
    (lookup : m.lookup "g" = .ok (.loc g)) (ordinary : m.inConstant = false)
    (room : m.blocks.size < 2^31) (fn : p.funcs.find? (·.name == helper.name) = some helper) :
    ∃ out, Path p (framed g m) (.live (.exec (effects e) :: k) vs m) [] (.live k vs out) ∧
      Frame g m out ∧ out.scopes = m.scopes ∧ out.blocks.size ≤ m.blocks.size + 1 ∧
      ∀ {mode key first es}, key.addr.block ≠ g.block → key.addr.block < m.blocks.size →
        Lexical.History p mode key first es ⟨.exec (effects e) :: k, vs, m⟩ →
        Lexical.History p mode key first es ⟨k, vs, out⟩ := by
  obtain ⟨out, path, frame, scopes, size⟩ := effects_internal e k vs h lookup ordinary room fn
  exact ⟨out, path.mono (fun _ step => step.1), frame, scopes, size,
    fun {_ _ _ _} apart old before => track path apart old before⟩

/-- Every prestate satisfies the same frame, including states in the helper
call, a fresh exception's propagation, and its handler. The effect block
returns with the original scopes, stack and continuation. -/
theorem effects_run (e : Effect) (k : Code) (vs : Stack) (h : Shared g m)
    (lookup : m.lookup "g" = .ok (.loc g)) (ordinary : m.inConstant = false)
    (room : m.blocks.size < 2^31) (fn : p.funcs.find? (·.name == helper.name) = some helper) :
    ∃ out, Path p (framed g m) (.live (.exec (effects e) :: k) vs m) [] (.live k vs out) ∧
      Frame g m out ∧ out.scopes = m.scopes ∧ out.blocks.size ≤ m.blocks.size + 1 := by
  obtain ⟨out, path, frame, scopes, size, _⟩ := effects_history e k vs h lookup ordinary room fn
  exact ⟨out, path, frame, scopes, size⟩

end Theseus.Lifetime

import Theseus.Framework.Automatic.Ledger

/-! A uniform exit rule. The destructor contract must account for every
survivor, preserve the exception while unwinding and restore the outer
scopes. The client must account for all live blocks before cleanup. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
open Library Library.Dynamic Library.Dynamic.Rollback
local bi (IProp CppGF)

variable {α : Type} {L : Ledger α} {p : Program} {m out : Memory} {rest : List Scope}
  {xs ys : List α} {n cost j : Nat} {i : Info} {e : Expr} {ss : List Stmt}
  {x : Int} {γ : GName} {Q : Post} {id pos : String} {word : Word}

structure Remaining (L : Ledger α) (xs : List α) (rest : List Scope) (m out : Memory)
    (cost : Nat) : Prop where
  scopes : out.scopes = rest
  size : out.blocks.size = m.blocks.size + cost
  keep : ∀ j, j < m.blocks.size → ¬L.owns xs j → out.blocks[j]? = m.blocks[j]?
  only : ∀ j b, out.blocks[j]? = some (some b) →
    m.blocks[j]? = some (some b) ∧ ¬L.owns xs j

def Cleanup (L : Ledger α) (p : Program) (xs : List α) (cost : Nat) :=
  ∀ {m : Memory} {rest : List Scope} {γ : GName} {k : Code} {vs : Stack},
    (∀ a ∈ xs, L.valid m a) → m.scopes = L.scope xs :: rest →
    (Memory.mk m.blocks rest).constantFloor = none → m.blocks.size + cost ≤ 2^31 →
    Rule γ p (.live (.leave :: k) vs m) m (L.resources γ xs) k vs
      (fun e out _ => iprop(⌜e = .fall ∧ Remaining L xs rest m out cost⌝))

theorem Remaining.empty (h : Remaining L xs rest m out cost) (before : Frame L xs rest n m) :
    reclaimed out := by
  intro j b alive
  obtain ⟨was,outside⟩ := h.only _ _ alive
  exact outside (before.cover _ _ was)

/-- Cleanup starts from the actual post-expression inventory and passes
    the reclaimed outer scope to the caller, preserving the event history. -/
theorem Cleanup.returned (cleanup : Cleanup L p xs cost) (frame : Frame L xs [{}] n m)
    (space : n + cost ≤ 2^31) (finish : Finish p γ x Q) :
    heap γ m ∗ L.resources γ xs ⊢
      wp p (.live (.leave :: .jump .ret :: endCall) [.num x] m) word Q := by
  refine (cleanup frame.live frame.scopes rfl (by rwa [frame.size])).use ?_
  intro exit out w
  iintro ⟨W,%done⟩
  obtain ⟨rfl,after⟩ := done
  simp only [resume]
  iapply finish _ _ after.scopes (after.empty frame) $$ W

theorem Run.ret {d : Nat} {z : Int} (read : Expression L p xs n e (.num z) ys cost)
    (answer : z = x) (cleanup : Cleanup L p ys d) (space : n + cost + d ≤ 2^31) :
    Run L p .normal xs n [.ret (some e)] x := by
  subst z
  intro γ Q m finish before
  let k := Instr.jump .ret :: End.suffix .normal
  have go : To p (.live (.exec (.ret (some e)) :: End.suffix .normal) [] m)
      (.live (.eval e :: k) [] m) := Segment.one rfl rfl
  apply go.wp
  refine result.use (read γ k [] before (fun _ _ => rfl)) ?_
  intro mid current
  have jump : To p (.live k [.num x] mid)
      (.live (.leave :: .jump .ret :: endCall) [.num x] mid) := Segment.one rfl rfl
  exact jump.wp (cleanup.returned current space finish)

theorem recovered (live : m.blocks[j]? = some (some (errorBlock x)))
    (only : ∀ l b, m.blocks[l]? = some (some b) → l = j) :
    reclaimed (released (Catch.padded m) j) := by
  intro l b hb
  have present := (Catch.prior (Array.getElem?_eq_some_iff.mp live).choose).trans live
  have ne : l ≠ j := by
    rintro rfl
    cases hb.symm.trans (released_at present)
  have prior := (released_other (Catch.padded m) ne).symm.trans hb
  have lt := (Array.getElem?_eq_some_iff.mp prior).choose
  simp only [Catch.padded,Array.size_push] at lt
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|small
  · subst l
    simp [Catch.padded] at prior
  exact ne (only l b ((Catch.prior small).symm.trans prior))

def handler (id pos : String) : Code :=
  .handler (Catch.handler id pos) [] :: End.normal.suffix

theorem receive (finish : Finish p γ x Q) (sc : m.scopes = [{},{}]) (nz : j ≠ 0)
    (live : m.blocks[j]? = some (some (errorBlock x)))
    (only : ∀ l b, m.blocks[l]? = some (some b) → l = j)
    (space : m.blocks.size < 2^31) :
    heap γ m ∗ Catch.rights γ j x ⊢
      wp p (.live (.propagate (Catch.object j) :: handler id pos) [] m) word Q := by
  have go := Catch.return_value (p := p) (k := End.normal.suffix) (vs := []) (id := id)
    (pos := pos) live nz space rfl
  let mid := released (Catch.padded m) j
  have scopes : mid.scopes = [{},{}] := sc
  have ret : To p (.live (.jump .ret :: End.normal.suffix) [.num x] mid)
      (.live (.jump .ret :: endCall) [.num x] {mid with scopes := [{}]}) := by
    have empty : mid.leave = {mid with scopes := [{}]} := by simp [Memory.leave,scopes]
    rw [← empty]
    exact Arguments.jumpScope (by simp [Memory.actions,Memory.interleaveExits,scopes])
  apply To.wp (go.trans ret)
  refine BIBase.Entails.trans ?_ wp_update
  have runtime : m.constantFloor = none := by simp [Memory.constantFloor,sc]
  have shift : heap γ mid ⊢ heap γ {mid with scopes := [{}]} :=
    heap.transport (fun _ _ h => h) rfl
  iintro H
  imod Catch.retire nz live runtime $$ H with W
  imodintro
  iapply shift.trans (finish _ _ rfl (recovered live only)) $$ W

def thrown (m : Memory) (x : Int) := install m (errorBlock x)

theorem startUnwind (rt : m.constantFloor = none) (room : m.blocks.size < 2^31) :
    To p (.live (.throwValue i .int :: .drop :: .leave :: handler id pos) [.num x] m)
      (.live (.leave :: .propagate (Catch.object m.blocks.size) :: handler id pos) [] (thrown m x)) := by
  have alloc : m.newException .int (.num x) = .ok (thrown m x,(Catch.object m.blocks.size).loc) := by
    simp [Memory.newException,Memory.reserve,Nat.not_le.mpr room,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact ⟨rfl,rfl⟩
  refine To.step (u := .live (.propagate (Catch.object m.blocks.size) :: .drop :: .leave ::
      handler id pos) [] (thrown m x)) ?_ rfl (Segment.one rfl rfl)
  change [enterUnwind (throwException i .int _ _ _)] = _
  have runtime : m.inConstant = false := by simp [Memory.inConstant,rt]
  rw [throwValue_iff.mp (ThrowValue.scalar (i := i) (k := .drop :: .leave :: handler id pos)
    (vs := []) runtime (by simp) alloc)]
  rfl

theorem unwind (finish : Finish p γ x Q) (current : Frame L xs [{},{}] n m)
    (cleanup : Cleanup L p xs cost) (space : n + cost + 2 ≤ 2^31) :
    heap γ m ∗ L.resources γ xs ⊢ wp p
      (.live (.throwValue i .int :: .drop :: .leave :: handler id pos) [.num x] m) [] Q := by
  have size : (thrown m x).blocks.size = m.blocks.size + 1 := Array.size_push _
  have prior : ∀ l, l < m.blocks.size → (thrown m x).blocks[l]? = m.blocks[l]? :=
    fun _ lt => by simp [thrown,install,Array.getElem?_push,Nat.ne_of_lt lt]
  have live : ∀ a ∈ xs, L.valid (thrown m x) a :=
    fun a ha => L.preserve (current.live a ha) (fun _ w => prior _ (L.bound (current.live a ha) w))
      ((prior 0 (Nat.pos_of_ne_zero current.nz)).trans current.zero) current.runtime
  have fresh : ¬L.owns xs m.blocks.size := by
    rintro ⟨a,ha,w⟩
    exact (Nat.lt_irrefl _) (L.bound (current.live a ha) w)
  have leave := cleanup (γ := γ) (k := .propagate (Catch.object m.blocks.size) :: handler id pos)
    (vs := []) live current.scopes rfl (by rw [size,current.size]; omega)
  apply To.wp (startUnwind current.runtime (by rw [current.size]; omega))
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,A⟩
  imod Catch.issue (x := x) current.nz current.runtime $$ W with ⟨W,E⟩
  imodintro
  iapply (leave.frame (Catch.rights γ m.blocks.size x)).use (fun e out ev => by
    iintro ⟨W,%facts,E⟩
    obtain ⟨rfl,after⟩ := facts
    have held := (after.keep _ (by omega) fresh).trans (installed m (errorBlock x))
    have only : ∀ l b, out.blocks[l]? = some (some b) → l = m.blocks.size := by
      intro l b h
      obtain ⟨alive,ne⟩ := after.only l b h
      have lt := (Array.getElem?_eq_some_iff.mp alive).choose
      apply Classical.byContradiction
      intro diff
      exact ne (current.cover _ _ ((prior l (by omega)).symm.trans alive))
    simp only [resume,List.nil_append]
    iapply receive (id := id) (pos := pos) finish after.scopes current.nz held only
      (by rw [after.size,size,current.size]; omega) $$ [$W $E])
  unfold thrown
  iframe

theorem Run.raise {d : Nat} {z : Int} (ty : e.info.ty = .int)
    (read : Expression L p xs n e (.num z) ys cost)
    (answer : z = x) (cleanup : Cleanup L p ys d) (space : n + cost + d + 2 ≤ 2^31) :
    Run L p (.catching id pos) xs n [.eval (.raise i (some e))] x := by
  subst z
  intro γ Q m finish before
  let last := End.catching id pos
  let k := Instr.throwValue i .int :: .drop :: last.suffix
  have go : To p (.live (.exec (.eval (.raise i (some e))) :: last.suffix) [] m)
      (.live (.eval e :: k) [] m) := by
    refine To.step (u := .live (.eval (.raise i (some e)) :: .drop :: last.suffix) [] m)
      rfl rfl (Segment.one ?_ rfl)
    unfold k
    rw [← ty]
    rfl
  apply go.wp
  refine result.use (read γ k [] before (fun _ _ => rfl)) ?_
  exact fun mid current => unwind (i := i) (id := id) (pos := pos) finish current cleanup space

/-! A return from a nested empty block can still have an arbitrary
statement suffix in its enclosing scope. Both the empty scope and the
active lexical inventory must be retired. -/

variable {α : Type} {L : Ledger α} {p : Program} {m : Memory} {rest : List Scope}
  {xs : List α} {n d : Nat} {γ : GName} {k : Code} {vs : Stack}
  {x z : Int} {e : Expr} {ss : List Stmt}

def Local (L : Ledger α) (p : Program) (xs : List α) (n : Nat) (e : Expr) (x : Int) :=
  ∀ {m rest γ}, Frame L xs rest n m →
    iprop(heap γ m ∗ L.resources γ xs ⊢ ⌜Eval p e m.enter (.num x) m.enter⌝)

theorem earlyJump (ss : List Stmt) :
    To p (.live (.jump .ret :: (ss.map Instr.exec ++ End.normal.suffix)) vs m)
      (.live (.leave :: .jump .ret :: endCall) vs m) := by
  have plan : Theseus.unwind .ret (ss.map Instr.exec ++ End.normal.suffix) =
      .leave :: .jump .ret :: endCall := by
    induction ss with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine Segment.one ?_ rfl
  change [State.live (Theseus.unwind .ret _) vs m] = _
  rw [plan]

theorem Run.inner (read : Local L p xs n e z) (answer : z = x)
    (cleanup : Cleanup L p xs d) (space : n + d ≤ 2^31) :
    Run L p .normal xs n (.block [.ret (some e)] :: ss) x := by
  subst z
  intro γ Q m finish frame
  iintro ⟨W,A⟩
  ihave %load := read frame $$ [$W $A]
  have path : To p (.live ((.block [.ret (some e)] :: ss).map Instr.exec ++ End.normal.suffix) [] m)
      (.live (.leave :: .jump .ret :: endCall) [.num x] m) :=
    Arguments.block.trans ((Arguments.ret load).trans ((Arguments.jumpScope rfl).trans (earlyJump ss)))
  iapply path.wp (cleanup.returned frame space finish) $$ [$W $A]

end Theseus.Framework.Automatic

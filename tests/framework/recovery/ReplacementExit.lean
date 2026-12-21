import Theseus.Applications.OwnerLedger

/-! A public unwind rule retaining the precise destructor observations and
    slot count on the way to the catch-by-value return continuation. -/
noncomputable section
namespace Theseus.Tests.Replacement
open Logic Logic.Indexed Library Library.Unique Framework.Automatic Applications.Owning
open Dynamic.Rollback (errorBlock)
open Iris Iris.BI
local bi (IProp CppGF)

def ReturnAt (p : Program) (γ : GName) (x : Int) (w : Word) (n : Nat) (Q : Logic.Post) :=
  ∀ m : Memory, m.scopes = [{}] → reclaimed m → m.blocks.size = n →
    iprop(heap γ m ⊢ wp p (.live (.jump .ret :: endCall) [.num x] m) w Q)

def Receipt (p : Program) (x : Int) (w : Word) (n : Nat) :=
  ∀ γ Q, ReturnAt p γ x w n Q → iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] Q)

variable {p : Program} {V : View} {xs : List Item} {m : Memory} {γ : GName}
  {x : Int} {w : Word} {n j : Nat} {Q : Logic.Post} {id pos : String} {i : Info}

theorem Receipt.complete (h : Receipt p x w n) : Complete p x :=
  fun γ Q finish => h γ Q fun m scope free _ => finish m w scope free

theorem Receipt.walk {v : Word} {o : Outcome} (h : Receipt p x w n)
    (path : RollbackTrace.Walk p .all (initial p) v (.final o)) : o = .normal x ∧ v = w := by
  refine closed_post (Φ := fun events actual => iprop(⌜actual = .normal x ∧ events = w⌝))
    ?_ path BIBase.Entails.rfl
  intro γ
  apply h
  intro out sc _ _
  apply (Arguments.mainReturn (by simp [Memory.actions,Memory.interleaveExits,sc])).wp
  apply wp_end
  iintro _
  ipureintro
  exact ⟨rfl,rfl⟩

/-- The exception is the only survivor. A copied handler parameter and
    the original exception ticket have different retirement steps. -/
theorem catchInt (finish : ReturnAt p γ x w (n+1) Q) (sc : m.scopes = [{},{}])
    (nz : j ≠ 0) (live : m.blocks[j]? = some (some (errorBlock x)))
    (only : ∀ l b, m.blocks[l]? = some (some b) → l = j)
    (size : m.blocks.size = n) (space : n < 2^31) :
    heap γ m ∗ Catch.rights γ j x ⊢
      wp p (.live (.propagate (Catch.object j) :: handler id pos) [] m) w Q := by
  have go := Catch.return_value (p := p) (k := End.normal.suffix) (vs := [])
    (id := id) (pos := pos) live nz (by omega) rfl
  let mid := Dynamic.released (Catch.padded m) j
  have scopes : mid.scopes = [{},{}] := sc
  have ret : To p (.live (.jump .ret :: End.normal.suffix) [.num x] mid)
      (.live (.jump .ret :: endCall) [.num x] {mid with scopes := [{}]}) := by
    have leave : mid.leave = {mid with scopes := [{}]} := by simp [Memory.leave,scopes]
    rw [← leave]
    exact Arguments.jumpScope (by simp [Memory.actions,Memory.interleaveExits,scopes])
  have count : mid.blocks.size = n+1 := by
    rw [Dynamic.released_size]; simp [Catch.padded,size]
  apply To.wp (go.trans ret)
  refine BIBase.Entails.trans ?_ wp_update
  have rt : m.constantFloor = none := by simp [Memory.constantFloor,sc]
  have shift : heap γ mid ⊢ heap γ {mid with scopes := [{}]} :=
    heap.transport (fun _ _ h => h) rfl
  iintro H
  imod Catch.retire nz live rt $$ H with W
  imodintro
  iapply shift.trans (finish _ rfl (recovered live only) count) $$ W

/-- Retain the exact word from the public destructor rule. Keep the
    exception framed across every destructor and hand it to the handler. -/
theorem recover (destroy : Destroy p V) (current : Frame (interface V) xs [{},{}] n m)
    (finish : ReturnAt p γ x (entries xs) (n + 1 + xs.length + 1) Q)
    (space : n + 1 + xs.length + 1 ≤ 2^31) :
    heap γ m ∗ V.items γ xs ⊢ wp p
      (.live (.throwValue i .int :: .drop :: .leave :: handler id pos) [.num x] m) [] Q := by
  have size : (thrown m x).blocks.size = m.blocks.size + 1 := Array.size_push _
  have prior : ∀ l, l < m.blocks.size → (thrown m x).blocks[l]? = m.blocks[l]? :=
    fun _ lt => by simp [thrown,Dynamic.install,Array.getElem?_push,Nat.ne_of_lt lt]
  have live : V.liveItems (thrown m x) xs :=
    fun a ha => V.keep (a := a) (current.live a ha)
      (fun _ w => prior _ (a.bound (current.live a ha) w))
  have fresh : ¬owns xs m.blocks.size := by
    rintro ⟨a,ha,w⟩
    exact (Nat.lt_irrefl _) (a.bound (current.live a ha) w)
  have leave := destroy.leave (γ := γ) (k := .propagate (Catch.object m.blocks.size) :: handler id pos)
    (vs := []) live current.scopes rfl (by rw [size,current.size]; omega)
  apply To.wp (startUnwind current.runtime (by rw [current.size]; omega))
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,A⟩
  imod Catch.issue (x := x) current.nz current.runtime $$ W with ⟨W,E⟩
  imodintro
  iapply (leave.frame (Catch.rights γ m.blocks.size x)).use (fun e out ev => by
    iintro ⟨W,%facts,E⟩
    obtain ⟨rfl,rfl,mid,done,rfl⟩ := facts
    have held := (done.other _ (by omega) fresh).trans (Dynamic.installed m (errorBlock x))
    have only : ∀ l b, mid.blocks[l]? = some (some b) → l = m.blocks.size := by
      intro l b h
      obtain ⟨alive,ne⟩ := done.survivor h
      have lt := (Array.getElem?_eq_some_iff.mp alive).choose
      apply Classical.byContradiction
      intro diff
      exact ne (current.cover _ _ ((prior l (by omega)).symm.trans alive))
    simp only [resume,List.nil_append]
    iapply catchInt (m := {mid with scopes := [{},{}]}) (id := id) (pos := pos)
      finish rfl current.nz held only (by change mid.blocks.size = _; rw [done.size,size,current.size])
      (by omega) $$ [$W $E])
  unfold thrown
  iframe

#print axioms Receipt.complete
#print axioms Receipt.walk
#print axioms catchInt
#print axioms recover
end Theseus.Tests.Replacement

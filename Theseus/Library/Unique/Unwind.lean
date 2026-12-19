import Theseus.Library.Catch
import Theseus.Library.Unique.UseAdopt

/-! Unwind any number of owner declarations under a catch by value.
Account for the surviving exception and the handler parameter before
returning through the ordinary main continuation. -/
noncomputable section
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
open Dynamic.Rollback (errorBlock)
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {m out : Memory} {xs : List Item}
  {post : Logic.Post} {x : Int} {j : Nat} {f : File} {s : Site} {i : Info}
  {pos call : String}

def pending (f : File) := Instr.handler f.handler [] :: normal

theorem handle (finish : Finish p γ x post) (sc : m.scopes = [{},{}])
    (nz : j ≠ 0) (live : m.blocks[j]? = some (some (errorBlock x)))
    (only : ∀ (l : Nat) b, m.blocks[l]? = some (some b) → l = j)
    (space : m.blocks.size < 2^31) :
    heap γ m ∗ Catch.rights γ j x ⊢
      wp p (.live (.propagate (Catch.object j) :: pending f) [] m) (entries xs) post := by
  have go := Catch.return_value (p := p) (k := normal) (vs := []) (id := f.answer)
    (pos := f.atPos 18 12) live nz space rfl
  let mid := Dynamic.released (Catch.padded m) j
  have scopes : mid.scopes = [{},{}] := sc
  have ret : To p (.live (.jump .ret :: normal) [.num x] mid)
      (.live ending [.num x] {mid with scopes := [{}]}) := by
    have endScope : mid.leave = {mid with scopes := [{}]} := by simp [Memory.leave,scopes]
    rw [← endScope]
    exact Arguments.jumpScope (by simp [Memory.actions,Memory.interleaveExits,scopes])
  have empty : reclaimed mid := by
    intro l b hb
    have present : (Catch.padded m).blocks[j]? = some (some (errorBlock x)) :=
      (Catch.prior (Array.getElem?_eq_some_iff.mp live).choose).trans live
    have ne : l ≠ j := by
      intro eq
      subst l
      cases hb.symm.trans (Dynamic.released_at present)
    have prior := (Dynamic.released_other (Catch.padded m) ne).symm.trans hb
    have lt := (Array.getElem?_eq_some_iff.mp prior).choose
    simp only [Catch.padded,Array.size_push] at lt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|small
    · subst l
      simp [Catch.padded] at prior
    exact ne (only l b ((Catch.prior small).symm.trans prior))
  apply To.wp (go.trans ret)
  refine BIBase.Entails.trans ?_ wp_update
  have runtime : m.constantFloor = none := by simp [Memory.constantFloor,sc]
  have shift : heap γ mid ⊢ heap γ {mid with scopes := [{}]} :=
    heap.transport (fun _ _ h => h) rfl
  iintro H
  imod Catch.retire nz live runtime $$ H with W
  imodintro
  iapply shift.trans (finish _ _ rfl empty) $$ W

theorem unwind (finish : Finish p γ x post) (spec : Spec p V)
    (c : Context V [{},{}] m xs) (space : m.blocks.size + xs.length + 2 ≤ 2^31) :
    heap γ m ∗ V.items γ xs ⊢ wp p
      (.live (.throwValue i .int :: .drop :: .leave :: pending f) [.num x] m) [] post := by
  let tmp := Dynamic.install m (errorBlock x)
  let ex := Catch.object m.blocks.size
  have alloc : m.newException .int (.num x) = .ok (tmp,ex.loc) := by
    have room : m.blocks.size < 2^31 := by omega
    simp [Memory.newException,Memory.reserve,Nat.not_le.mpr room,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact ⟨rfl,rfl⟩
  have start : To p (.live (.throwValue i .int :: .drop :: .leave :: pending f) [.num x] m)
      (.live (.leave :: .propagate ex :: pending f) [] tmp) := by
    refine To.step (u := .live (.propagate ex :: .drop :: .leave :: pending f) [] tmp)
      ?_ rfl (Segment.one rfl rfl)
    change [enterUnwind (throwException i .int (.drop :: .leave :: pending f) [.num x] m)] = _
    have runtime : m.inConstant = false := by simp [Memory.inConstant,c.runtime]
    rw [throwValue_iff.mp (ThrowValue.scalar (i := i) (k := .drop :: .leave :: pending f)
      (vs := []) runtime (by simp) alloc)]
    rfl
  have size : tmp.blocks.size = m.blocks.size + 1 := Array.size_push _
  have prior : ∀ l : Nat, l < m.blocks.size → tmp.blocks[l]? = m.blocks[l]? :=
    fun _ lt => by simp [tmp,Dynamic.install,Array.getElem?_push,Nat.ne_of_lt lt]
  have items : V.liveItems tmp xs := fun a ha =>
    V.keep (a := a) (c.live a ha) (fun _ w => prior _ (a.bound (c.live a ha) w))
  have outside : ¬owns xs m.blocks.size := by
    rintro ⟨a,ha,w⟩
    exact (Nat.lt_irrefl _) (a.bound (c.live a ha) w)
  have leave := spec.destroy.leave (γ := γ) (k := .propagate ex :: pending f) (vs := [])
    items c.scopes rfl (by omega)
  apply start.wp
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,H⟩
  imod Catch.issue (x := x) c.nz c.runtime $$ W with ⟨W,E⟩
  imodintro
  iapply (leave.frame (Catch.rights γ m.blocks.size x)).use (fun e out ev => by
    iintro ⟨W,%facts,E⟩
    obtain ⟨rfl,rfl,mid,cleared,rfl⟩ := facts
    have live := (cleared.other _ (by omega) outside).trans (Dynamic.installed m (errorBlock x))
    have only : ∀ (l : Nat) b, mid.blocks[l]? = some (some b) → l = m.blocks.size := by
      intro l b h
      obtain ⟨alive,ne⟩ := cleared.survivor h
      have lt := (Array.getElem?_eq_some_iff.mp alive).choose
      apply Classical.byContradiction
      intro n
      exact ne (c.cover _ _ ((prior l (by omega)).symm.trans alive))
    simp only [resume,List.nil_append]
    iapply handle (m := {mid with scopes := [{},{}]}) (f := f) (xs := xs) finish rfl
      c.nz live only (by change mid.blocks.size < _; rw [cleared.size]; omega) $$ [$W $E])
  iframe

theorem read_throw (finish : Finish p γ x post) (spec : Spec p V)
    (c : Context V [{},{}] m (⟨s,some (j,x)⟩::xs))
    (bound : m.lookup s.id = .ok (.loc s.loc))
    (space : m.blocks.size + xs.length + 4 ≤ 2^31) :
    Goal p V γ m (⟨s,some (j,x)⟩::xs)
      (.exec (.eval (.raise i (some (read pos call s.id)))) :: .leave :: pending f) post := by
  let tail := Instr.throwValue i .int :: .drop :: .leave :: pending f
  have start : To p (.live (.exec (.eval (.raise i (some (read pos call s.id)))) ::
        .leave :: pending f) [] m) (.live (.eval (read pos call s.id) :: tail) [] m) :=
    To.step rfl rfl (Segment.one rfl rfl)
  have rule := read_get (γ := γ) (k := tail) (vs := []) (pos := pos) (call := call)
    (s := s) (j := j) (x := x) spec.get (c.live _ (.head _)) bound (fun _ _ => rfl) (by omega)
  unfold Goal
  apply start.wp
  rw [View.items]
  refine (rule.frame (V.items γ xs)).use ?_
  intro e out ev
  unfold sameRead
  iintro ⟨W,⟨%facts,H⟩,T⟩
  obtain ⟨rfl,rfl,_,step⟩ := facts
  simp only [resume,List.nil_append]
  have run := unwind (f := f) (i := i) finish spec (c.read step)
    (by rw [step.size,List.length_cons]; omega)
  rw [View.items] at run
  iapply run $$ [$W $H $T]

end Theseus.Library.Unique.Caller

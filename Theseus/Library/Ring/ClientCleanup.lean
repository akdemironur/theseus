import Theseus.Library.Ring.ClientStart

/-! Return the borrow before ending the backing allocation. Caller
locals listed before the span are already retired by their interleaved
cleanup steps. Expiration must skip each dead slot. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Pending (n : Nat) (m : Memory) : Prop where
  scopes : ∃ names ids, m.scopes = [{names,owned := ids ++ [2,1],exits := [("",.loc ⟨2,0⟩)]},{}] ∧
    ∀ i ∈ ids, m.blocks[i]? = some none
  covers : ∀ j b, m.blocks[j]? = some (some b) →
    (fresh n).owns j ∨ j = 1 ∧ Reverse.Client.Plain b

variable {p : Program} {V : View} {A : Attachment} {n : Nat} {m out : Memory}
  {γ : GName} {xs cells : List Int} {answer : Int} {hist : Logic.Word}

theorem Context.pending (ctx : Context n m) : Pending n m :=
  ⟨⟨(fresh n).scheduled.names,[],ctx.scopes,by simp⟩,ctx.covers⟩

def survivors (m : Memory) : Memory := ⟨m.blocks,[{owned := [1]},{}]⟩

theorem Pending.cleaned (h : Pending n m) (gone : Destroyed (fresh n) m out) :
    Reverse.Client.Footprint (survivors out) [1] := by
  refine ⟨⟨[],rfl⟩,?_⟩
  intro i b hb
  change out.blocks[i]? = some (some b) at hb
  have outside : ¬ (fresh n).owns i := by
    intro inside
    simp [gone.retired _ inside] at hb
  rw [gone.same _ outside] at hb
  obtain ⟨eq,plain⟩ := (h.covers i b hb).resolve_left outside
  exact ⟨by simp [eq],plain⟩

theorem Pending.leave (h : Pending n m) (gone : Destroyed (fresh n) m out) :
    out.leave = (survivors out).leave := by
  obtain ⟨names,ids,scope,spent⟩ := h.scopes
  have dead : ∀ i ∈ ids ++ [2], out.blocks[i]? = some none := by
    intro i hi
    by_cases inside : (fresh n).owns i
    · exact gone.retired _ inside
    rw [gone.same _ inside]
    apply spent
    rcases List.mem_append.mp hi with prior|root
    · exact prior
    · simp at root
      exact (inside (.inl root)).elim
  let base := Memory.mk out.blocks [{}]
  let step := fun (mem : Memory) (i : Nat) =>
    match mem.blocks[i]? with
    | some (some {storage := .member,..}) => mem
    | _ => mem.expire i
  have skip : ∀ is : List Nat, (∀ i ∈ is, out.blocks[i]? = some none) →
      is.foldl step base = base := by
    intro is
    induction is with
    | nil => exact fun _ => rfl
    | cons i is ih =>
      intro all
      have gone := all i (by simp)
      have expired : Memory.retire out.blocks.size out.blocks i = out.blocks := by
        cases out.blocks.size <;> simp [Memory.retire,gone]
      have same : step base i = base := by simp [step,base,gone,Memory.expire,expired]
      rw [List.foldl_cons,same]
      exact ih (fun j mem => all j (by simp [mem]))
  simp only [Memory.leave,gone.scopes,scope]
  change (ids ++ ([2] ++ [1])).foldl step base = [1].foldl step base
  rw [← List.append_assoc,List.foldl_append,skip _ dead]

def expiry : Code := [.expire,.jump .ret,.endCall "main" .int]
def destroyCode : Code := .destroy "" (.loc ⟨2,0⟩) :: expiry
def returning : Code := [.jump .ret,.leave,.endCall "main" .int]

theorem sweep (h : Pending n m) (gone : Destroyed (fresh n) m out) (size : cells.length = n) :
    heap γ out ∗ slice γ (fresh n).base 0 cells ∗ owner γ 1 .auto .int n ⊢
      wp p (.live expiry [.num answer] out) hist (post answer) := by
  have release := Reverse.Client.cleanup (γ := γ) (objects := [(1,cells)])
    (m := survivors out) (h.cleaned gone)
  have transport : heap γ out ⊢ heap γ (survivors out) :=
    heap.transport (fun _ _ h => h) rfl
  have endScope : To p (.live expiry [.num answer] out)
      (.live [.jump .ret,.endCall "main" .int] [.num answer] out.leave) := Segment.one rfl rfl
  apply endScope.wp
  rw [h.leave gone]
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨H,X,A⟩
  ihave H := transport $$ H
  have issue : slice γ (fresh n).base 0 cells ∗ owner γ 1 .auto .int n ⊢
      Reverse.Client.issued γ [(1,cells)] := by
    simp only [Reverse.Client.issued,size,show (fresh n).base = ⟨1,0⟩ by rfl]
    iintro ⟨X,A⟩
    iframe
  ihave I := issue $$ [$X $A]
  imod release $$ [$H $I] with ⟨H,%clean⟩
  imodintro
  have none : (survivors out).leave.actions = [] := by
    simp [Memory.actions,clean.2,Memory.interleaveExits]
  iapply (Arguments.mainReturn none).wp (wp_end ?_) $$ H
  iintro _
  unfold post results
  ipureintro
  rfl

theorem destroy (api : Spec p V A) (h : Pending n m) (held : A.held (fresh n) m)
    (live : V.live (fresh n).site n m) :
    heap γ m ∗ rights V γ n xs ⊢ wp p (.live destroyCode [.num answer] m) hist (post answer) := by
  refine api.destroy (fresh n) γ n xs m expiry [.num answer] held live hist (post answer)
    (owner γ 1 .auto .int n) ?_
  intro e out ev
  iintro ⟨H,⟨%cells,%facts,X⟩,A⟩
  obtain ⟨rfl,rfl,gone,physical,_⟩ := facts
  simp only [resume,List.append_nil,show (fresh n).gen = 0 by rfl]
  iapply sweep h gone physical.1 $$ [$H $X $A]

theorem finish (api : Spec p V A) (ctx : Context n m) (held : A.held (fresh n) m)
    (live : V.live (fresh n).site n m) :
    heap γ m ∗ rights V γ n xs ⊢ wp p (.live returning [.num answer] m) hist (post answer) := by
  obtain ⟨b,hb,hphase⟩ := A.active held
  change m.blocks[2]? = some (some b) at hb
  have actions : m.actions = [("",.loc ⟨2,0⟩)] := by
    have scope : m.scopes =
        [{names := (fresh n).scheduled.names,owned := [2,1],exits := [("",.loc ⟨2,0⟩)]},{}] :=
      ctx.scopes
    simp only [Memory.actions,scope,List.filter_cons,hb]
    simp [hphase,Memory.interleaveExits,show (Phase.live != Phase.ended) = true by rfl]
    intro impossible
    cases impossible
  have leave : To p (.live returning [.num answer] m) (.live destroyCode [.num answer] m) := by
    refine To.step (u := .live [.leave,.jump .ret,.endCall "main" .int] [.num answer] m)
      rfl rfl (Segment.one ?_ rfl)
    change [State.live (cleanupCode m ++ [.jump .ret,.endCall "main" .int]) [.num answer] m] = _
    simp only [cleanupCode,actions]
    rfl
  exact leave.wp (destroy api ctx.pending held live)

end Theseus.Library.Ring.Client

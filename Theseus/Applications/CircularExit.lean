import Theseus.Applications.CircularFrame

/-! Obtain the slice via the public end-of-borrow contract. Retire
    younger locals first and account for skipped dead slots on scope exit. -/
noncomputable section
namespace Theseus.Applications.Circular
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
local bi (IProp CppGF)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {u o t l q : String} {n j cost budget : Nat} {m out : Memory} {γ : GName}
  {xs ys : List Int} {x answer : Int} {ss : List Stmt} {W : Nat → Prop}

variable {hist : Logic.Word} {cells : List Int}

def rights (u o : String) (V : View) (γ : GName) (n : Nat) (xs : List Int) :=
  iprop(V.own (fresh u o n).site n γ xs ∗ owner γ 1 .auto .int n)

theorem Base.pending (ctx : Base u o n m) : Pending u o n m :=
  ⟨⟨(fresh u o n).scheduled.names,[],ctx.scopes,by simp⟩,ctx.covers⟩

def survivors (m : Memory) : Memory := ⟨m.blocks,[{names := [("",⟨1,0⟩)],owned := [1]},{}]⟩

theorem Pending.cleaned {cells : List Int} (h : Pending u o n m) (gone : Destroyed (fresh u o n) m out) :
    Buffer.Caller.ScopeOK (survivors out) [⟨"",1,cells⟩] := by
  refine ⟨rfl,?_⟩
  intro i b hb
  change out.blocks[i]? = some (some b) at hb
  have outside : ¬ (fresh u o n).owns i := by
    intro inside
    simp [gone.retired _ inside] at hb
  rw [gone.same _ outside] at hb
  obtain ⟨eq,plain⟩ := (h.covers i b hb).resolve_left outside
  exact ⟨by simp [Buffer.Caller.lexical,eq],plain⟩

theorem Pending.leave (h : Pending u o n m) (gone : Destroyed (fresh u o n) m out) :
    out.leave = (survivors out).leave := by
  obtain ⟨names,ids,scope,spent⟩ := h.scopes
  have dead : ∀ i ∈ ids ++ [2], out.blocks[i]? = some none := by
    intro i hi
    by_cases inside : (fresh u o n).owns i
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

theorem sweep (h : Pending u o n m) (gone : Destroyed (fresh u o n) m out) (size : cells.length = n) :
    heap γ out ∗ slice γ (fresh u o n).base 0 cells ∗ owner γ 1 .auto .int n ⊢
      wp p (.live expiry [.num answer] out) hist (post answer) := by
  have release := Buffer.Caller.cleanup (γ := γ) (ds := [⟨"",1,cells⟩])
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
  have issue : slice γ (fresh u o n).base 0 cells ∗ owner γ 1 .auto .int n ⊢
      Buffer.Caller.Holdings γ [⟨"",1,cells⟩] := by
    simp only [Buffer.Caller.Holdings,Buffer.Caller.Tokens,size,show (fresh u o n).base = ⟨1,0⟩ by rfl]
    iintro ⟨X,A⟩
    iframe
  ihave I := issue $$ [$X $A]
  imod release $$ [$H $I] with ⟨H,%clean⟩
  imodintro
  have none : (survivors out).leave.actions = [] := by
    simp [Memory.actions,clean.1,Memory.interleaveExits]
  iapply (Arguments.mainReturn none).wp (wp_end ?_) $$ H
  iintro _
  unfold post results
  ipureintro
  rfl

theorem destroy (api : Spec p V A) (h : Pending u o n m) (held : A.held (fresh u o n) m)
    (live : V.live (fresh u o n).site n m) :
    heap γ m ∗ rights u o V γ n xs ⊢ wp p (.live destroyCode [.num answer] m) hist (post answer) := by
  refine api.destroy (fresh u o n) γ n xs m expiry [.num answer] held live hist (post answer)
    (owner γ 1 .auto .int n) ?_
  intro e out ev
  iintro ⟨H,⟨%cells,%facts,X⟩,A⟩
  obtain ⟨rfl,rfl,gone,physical,_⟩ := facts
  simp only [resume,List.append_nil,show (fresh u o n).gen = 0 by rfl]
  iapply sweep h gone physical.1 $$ [$H $X $A]

def preceding (ids : List Nat) :=
  ids.map (fun j => ("",Value.loc ⟨j,0⟩)) ++ [("",Value.loc ⟨2,0⟩)]

def destroyAll (ids : List Nat) : Code :=
  ids.map (fun j => Instr.destroy "" (.loc ⟨j,0⟩)) ++ destroyCode

variable {ids : List Nat} {names : List (String × Addr)}

theorem localActions (listing : m.scopes =
    [{names,owned := ids ++ [2,1],exits := [("",.loc ⟨2,0⟩)]},{}])
    (held : A.held (fresh u o n) m) (all : ∀ j ∈ ids, Scalar j m) :
    m.actions = preceding ids := by
  obtain ⟨root,present,phase⟩ := A.active held
  change m.blocks[2]? = some (some root) at present
  let active := fun (j : Nat) => m.blocks[j]?.join.any fun b =>
    b.phase != .ended || b.owedAt.isSome
  have rootActive : active 2 = true := by simp [active,present,phase]; exact .inl rfl
  have filtered : ids.filter active = ids := by
    apply List.filter_eq_self.mpr
    intro i h
    obtain ⟨b,hb,good,_⟩ := (all i h).active
    simp [active,hb,good.2.2.1]; exact .inl rfl
  have exits : m.actions = Memory.interleaveExits (ids ++ (2 :: [1].filter active))
      [("",.loc ⟨2,0⟩)] := by
    simp only [Memory.actions,listing,List.filter_append]
    change Memory.interleaveExits (ids.filter active ++ List.filter active [2,1])
      (List.filter (fun _ => active 2) [("",.loc ⟨2,0⟩)]) = _
    simp only [List.filter_cons,List.filter_nil,filtered,rootActive,↓reduceIte]
  rw [exits]
  clear listing filtered exits
  induction ids with
  | nil =>
    simp [Memory.interleaveExits,preceding]
    intro impossible
    cases impossible
  | cons i ids ih =>
    have ne : 2 ≠ i := Nat.ne_of_lt (Nat.lt_trans (by decide) (all i (by simp)).away)
    have eq : (Value.loc ⟨2,0⟩ == Value.loc ⟨i,0⟩) = false := by
      change (2 == i && (0 : Nat) == 0) = false
      simp [beq_eq_false_iff_ne.mpr ne]
    simp only [List.cons_append,Memory.interleaveExits,eq,Bool.false_eq_true,↓reduceIte]
    exact congrArg (("",Value.loc ⟨i,0⟩) :: ·)
      (ih (fun j h => all j (List.mem_cons_of_mem _ h)))

theorem localLeave (actions : m.actions = preceding ids) (x : Int) :
    To p (.live returning [.num x] m) (.live (destroyAll ids) [.num x] m) := by
  refine To.step (u := .live [.leave,.jump .ret,.endCall "main" .int] [.num x] m)
    rfl rfl (Segment.one ?_ rfl)
  change [State.live (cleanupCode m ++ [.jump .ret,.endCall "main" .int]) [.num x] m] = _
  simp only [cleanupCode,actions,preceding,List.map_append,List.map_map,List.append_assoc]
  rfl

end Theseus.Applications.Circular

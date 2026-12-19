import Theseus.Framework.BorrowedMove

noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {F : Family α} {api : Protocol α} {p : Program} {m out : Memory}
  {s : Scope} {n j i k cost : Nat} {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName}
  {a b : Asset α} {ds rest : List (Asset α)} {xs ys : List Int} {ss : List Stmt}
  {id name loc : String} {answer z : Int}

private def retire (m : Memory) (j : Nat) : Memory :=
  match m.blocks[j]? with
  | some (some {storage := .member, ..}) => m
  | _ => m.expire j

def dropAll (m : Memory) (ids : List Nat) :=
  ids.foldl retire { m with scopes := [{}] }

def GoneSlots (m : Memory) (ids : List Nat) := ∀ j ∈ ids, m.blocks[j]? = some none

def EmptyScope (m : Memory) := m.scopes = [{}] ∧
  ∀ (j : Nat) (b : Block), m.blocks[j]? ≠ some (some b)

variable {dead ids : List Nat} {u : Block}

private theorem skipGone (h : GoneSlots m dead) :
    dropAll m (dead ++ ids) = dropAll m ids := by
  induction dead with
  | nil => rfl
  | cons i rest ih =>
    have clear : retire {m with scopes := [{}]} i = {m with scopes := [{}]} := by
      have eq := h i (.head _)
      simp only [retire,eq,Memory.expire]
      cases m.blocks.size <;> simp [Memory.retire,eq]
    simp only [dropAll,List.cons_append,List.foldl_cons,clear]
    exact ih (fun j hj => h j (.tail _ hj))

private theorem erase (simple : Library.ScalarExit.Simple u)
    (pres : m.blocks[j]? = some (some u)) :
    dropAll m (j::ids) = dropAll (clear m j) ids := by
  have lt := (Array.getElem?_eq_some_iff.mp pres).choose
  obtain ⟨⟨auto,whole,els,pending,fields⟩,_⟩ := simple
  have eq : Memory.retire m.blocks.size m.blocks j = m.blocks.setIfInBounds j none := by
    cases size : m.blocks.size with
    | zero => omega
    | succ n => simp [Memory.retire,pres,whole,els,pending,fields]
  cases u
  simp only at auto
  subst_vars
  simp [dropAll,retire,pres,clear,Memory.expire,eq,Library.Dynamic.released]

theorem retireData (h : Context F m s n (.data j xs::ds)) :
    heap γ m ∗ Token F γ (.data j xs) ∗ Wallet F γ ds ⊢ |==>
      (heap γ (clear m j) ∗ Wallet F γ ds) := by
  rw [Token]
  unfold atSlot
  iintro ⟨W,⟨O,A⟩,L⟩
  ihave %alloc := owner_agreement $$ [$W $O]
  obtain ⟨_,own⟩ := alloc
  imod retire_array (xs := xs) (g := 0) (out := clear m j) own
    (Library.Dynamic.released_at own.present)
    (fun _ => Library.Dynamic.released_other m) h.runtime $$ [$W $O $A] with W
  imodintro
  iframe

def Sweep (F : Family α) (ds : List (Asset α)) (ids : List Nat) :=
  ∀ γ m s n, Context F m s n ds → iprop(heap γ m ∗ Wallet F γ ds ⊢ |==>
    (heap γ (dropAll m ids) ∗ ⌜EmptyScope (dropAll m ids)⌝))

theorem Sweep.done : Sweep F [] [] := by
  intro γ m s n ctx
  iintro ⟨W,-⟩
  imodintro
  ihave H := heap.transport (m := m) (out := dropAll m []) (fun _ _ h => h) rfl $$ W
  iframe
  ipureintro
  refine ⟨rfl,?_⟩
  intro i b hb
  obtain ⟨_,mem,_⟩ := ctx.cover _ _ hb
  cases mem

theorem Sweep.data (sel : Select j ds (.data j xs) rest)
    (sep : Separate F.width (.data j xs) rest) (tail : Sweep F rest ids) :
    Sweep F ds (j::ids) := by
  intro γ m s n h
  have ctx := h.perm sel.perm
  obtain ⟨_,_,present,simple,_⟩ :=
    (show Plain m j xs.length from ctx.valid _ (.head _))
  rw [erase simple present]
  iintro ⟨W,S⟩
  ihave ⟨T,F⟩ := sel.get $$ S
  imod retireData ctx $$ [$W $T $F] with ⟨W,F⟩
  iapply tail _ _ _ _ (ctx.remove sep) $$ [$W $F]

def post (answer : Int) := results (· = answer) (fun _ => False)
def close (acts : List (String × Value)) :=
  acts.map (fun (name, obj) => Instr.destroy name obj) ++ [.expire,.jump .ret,.endCall "main" .int]

def Finish (p : Program) (api : Protocol α) (s : Scope) (n : Nat) (ds : List (Asset α))
    (dead : List Nat) (acts : List (String × Value)) (answer : Int) :=
  Contract p api → ∀ γ m, Context api.family m s n ds → GoneSlots m dead →
    iprop(heap γ m ∗ Wallet api.family γ ds ⊢
      wp p (.live (close acts) [.num answer] m) [] (post answer))

theorem Finish.last (order : s.owned = dead ++ s.owned.drop dead.length)
    (cleanup : Sweep api.family ds (s.owned.drop dead.length)) :
    Finish p api s n ds dead [] answer := by
  intro _ γ m ctx gone
  have eq : m.leave = dropAll m (s.owned.drop dead.length) := by
    have same : m.leave = dropAll m s.owned := by simp only [Memory.leave,ctx.scopes]; rfl
    rw [same]
    exact (congrArg (dropAll m) order).trans (skipGone gone)
  have expire : To p (.live (close []) [.num answer] m)
      (.live [.jump .ret,.endCall "main" .int] [.num answer] m.leave) := Segment.one rfl rfl
  apply expire.wp
  rw [eq]
  refine BIBase.Entails.trans ?_ wp_update
  iintro H
  imod cleanup _ _ _ _ ctx $$ H with ⟨W,%empty⟩
  imodintro
  have noMore : (dropAll m (s.owned.drop dead.length)).actions = [] := by
    simp [Memory.actions,empty.1,Memory.interleaveExits]
  iapply (Arguments.mainReturn noMore).wp (wp_end ?_) $$ W
  iintro _
  unfold post results
  ipureintro
  rfl

variable {acts : List (String × Value)}

theorem Finish.data (sel : Select j ds (.data j xs) rest)
    (sep : Separate api.family.width (.data j xs) rest)
    (tail : Finish p api s n rest (dead ++ [j]) acts answer) :
    Finish p api s n ds dead (("",.loc (atSlot j))::acts) answer := by
  intro spec γ m h gone
  have ctx := h.perm sel.perm
  obtain ⟨nz,_,present,simple,_⟩ :=
    (show Plain m j xs.length from ctx.valid _ (.head _))
  have retired : GoneSlots (clear m j) (dead ++ [j]) := by
    intro i hi
    by_cases hit : i = j
    · subst i
      exact Library.Dynamic.released_at present
    exact (Library.Dynamic.released_other m hit).trans (gone _ (by simpa [hit] using hi))
  have step : To p (.live (close (("",.loc (atSlot j))::acts)) [.num answer] m)
      (.live (close acts) [.num answer] (clear m j)) := Library.ScalarExit.destroy simple nz present
  apply To.wp step
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,S⟩
  ihave ⟨T,F⟩ := sel.get $$ S
  imod retireData ctx $$ [$W $T $F] with ⟨W,F⟩
  imodintro
  iapply tail spec _ _ (ctx.remove sep) retired $$ [$W $F]

theorem Finish.object (sel : Select r.root ds (.object r x) rest)
    (sep : Separate api.family.width (.object r x) rest)
    (older : r.base < r.root)
    (tail : ∀ cells : List Int,
      Finish p api s n (.data r.base cells::rest) (dead ++ [r.root]) acts answer) :
    Finish p api s n ds dead (("",.loc (atSlot r.root))::acts) answer := by
  intro spec γ m h gone
  have ctx := h.perm sel.perm
  obtain ⟨live,_⟩ := ctx.valid _ (.head _)
  have openWallet := sel.get (F := api.family) (γ := γ)
  rw [Token] at openWallet
  refine BIBase.Entails.trans (sep_mono_right openWallet) ?_
  refine BIBase.Entails.trans ?_ (spec.destroy r γ x m (close acts) [.num answer] live [] (post answer)
    iprop(owner γ r.base .auto .int r.size ∗ Wallet api.family γ rest) ?_)
  · iintro ⟨W,⟨Q,A⟩,F⟩
    iframe
  · intro e out ev
    iintro ⟨W,⟨%cells,%facts,X⟩,A,F⟩
    obtain ⟨rfl,rfl,released,size⟩ := facts
    have retired : GoneSlots out (dead ++ [r.root]) := by
      intro i hi
      by_cases inside : r.inside api.family.width i
      · exact released.retired _ inside
      have diff : i ≠ r.root := by rintro rfl; exact inside ⟨Nat.le_refl _,by omega⟩
      exact (released.prior _ inside).trans (gone _ (by simpa [diff] using hi))
    simp only [resume,List.append_nil]
    iapply tail cells spec _ _ (ctx.dead released size older sep) retired
    rw [Wallet,Token,size]
    iframe

end Theseus.Framework.Borrowed

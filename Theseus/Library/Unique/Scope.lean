import Theseus.Library.Unique.Account

/-! An arbitrary stack of automatic owners. Scope exit destroys them in
reverse declaration order. All live permissions are returned by the
caller, including the integer permissions lent to borrowers. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Item where
  site : Site
  held : Holding

def Item.owns (a : Item) (j : Nat) := a.site.ownsBlock j ∨ targetOf a.held = some j
def owns (xs : List Item) (j : Nat) := ∃ a ∈ xs, a.owns j
def disposeList (xs : List Item) := xs.filterMap (fun a => targetOf a.held)
def entries (xs : List Item) := xs.flatMap (fun a => entry a.site)
def teardown (xs : List Item) : Code := xs.map (fun a => .destroy dtorName (.loc a.site.loc))
def View.liveItems (V : View) (m : Memory) (xs : List Item) :=
  ∀ a ∈ xs, V.valid m a.site a.held

def View.items (V : View) (γ : GName) : List Item → Assertion
  | [] => iprop(emp)
  | a::xs => iprop(V.own γ a.site a.held ∗ V.items γ xs)

def Item.Away (a b : Item) := a.site.root ≠ b.site.root ∧ Apart a.held b.held

variable {m mid out : Memory} {V : View} {γ : GName} {a b : Item} {xs : List Item} {j : Nat}

theorem owns_cons : owns (a :: xs) j ↔ a.owns j ∨ owns xs j := by simp [owns]

theorem View.away (V : View) :
    V.own γ a.site a.held ∗ V.own γ b.site b.held ⊢ ⌜a.Away b⌝ := by
  unfold View.own
  iintro ⟨⟨X,A⟩,Y,B⟩
  ihave %ne := V.distinct $$ [$X $Y]
  ihave %apart := asset.apart $$ [$A $B]
  ipureintro
  exact ⟨ne,apart⟩

theorem View.away_all (V : View) :
    V.items γ (a :: xs) ⊢ ⌜∀ b ∈ xs, a.Away b⌝ := by
  induction xs with
  | nil => iintro _; ipureintro; simp
  | cons b xs ih =>
    rw [View.items] at ih
    rw [View.items,View.items]
    iintro ⟨A,B,T⟩
    ihave %head := V.away (a := a) (b := b) $$ [$A $B]
    ihave %tail := ih $$ [$A $T]
    ipureintro
    exact List.forall_mem_cons.mpr ⟨head,tail⟩

theorem Item.bound (ok : V.valid m a.site a.held) (mem : a.owns j) : j < m.blocks.size := by
  rcases mem with w|w
  · exact V.in_bounds ok.1 w
  · have t := ok.2
    rw [w] at t
    exact t.bound

theorem Item.disjoint (l : V.valid m a.site a.held) (r : V.valid m b.site b.held)
    (away : a.Away b) (first : a.owns j) (second : b.owns j) : False := by
  rcases first with w|w <;> rcases second with t|t
  · exact V.separate l.1 r.1 away.1 w t
  · have h := r.2
    rw [t] at h
    exact V.outside l.1 h w
  · have h := l.2
    rw [w] at h
    exact V.outside r.1 h t
  · exact away.2 j w t

theorem View.keep (V : View) (ok : V.valid m a.site a.held)
    (same : ∀ j, a.owns j → out.blocks[j]? = m.blocks[j]?) : V.valid out a.site a.held :=
  ⟨V.frame ok.1 (fun _ w => same _ (.inl w)),ok.2.transport (fun _ w _ => same _ (.inr w))⟩

theorem View.remaining (V : View) (live : V.liveItems m (a::xs))
    (away : ∀ b ∈ xs, a.Away b) (gone : Destroyed a.site (targetOf a.held) m out) :
    V.liveItems out xs := by
  intro b mem
  have ok := live b (.tail _ mem)
  exact V.keep (a := b) ok (fun j w => gone.other j (b.bound ok w)
    (fun bad => a.disjoint (live a (.head _)) ok (away b mem) bad w))

end Theseus.Library.Unique

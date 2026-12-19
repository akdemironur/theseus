import Theseus.Framework.BorrowedSweep

noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {F : Family α} {api : Protocol α} {p : Program} {m out : Memory}
  {s : Scope} {n j i k cost : Nat} {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName}
  {a b : Asset α} {ds rest : List (Asset α)} {xs ys : List Int} {ss : List Stmt}
  {id name loc : String} {answer z : Int}

inductive Active (ds : List (Asset α)) (j : Nat) : Prop where
  | data {xs tail} : Select j ds (.data j xs) tail → Active ds j
  | instanceAt {base size id x tail} :
      Select j ds (.object ⟨id,j,base,size⟩ x) tail → Active ds j
  | buffer {root size id x tail} :
      Select root ds (.object ⟨id,root,j,size⟩ x) tail → Active ds j

inductive Checked (ds : List (Asset α)) : List Nat → Prop where
  | nil : Checked ds []
  | cons {j js} : Active ds j → Checked ds js → Checked ds (j::js)

def exitSlot : String × Value → Nat
  | (_, .loc a) => a.block
  | _ => 0

theorem Active.live (h : Context F m s n ds) (active : Active ds j) :
    ∃ b, m.blocks[j]? = some (some b) ∧ b.phase = .live := by
  have liveData : ∀ len, Plain m j len → ∃ b, m.blocks[j]? = some (some b) ∧
      b.phase = .live := by
    rintro _ ⟨_,b,hb,simple,_⟩
    exact ⟨_,hb,simple.2.2.1⟩
  cases active with
  | data sel => exact liveData _ ((h.perm sel.perm).valid _ (.head _))
  | instanceAt sel => exact F.active (And.left ((h.perm sel.perm).valid _ (.head _)))
  | buffer sel => exact liveData _ (And.right ((h.perm sel.perm).valid _ (.head _)))

theorem Checked.mem {ids : List Nat} (h : Checked ds ids) (mem : j ∈ ids) :
    Active ds j := by
  induction h with
  | nil => cases mem
  | cons a _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact a
    exact ih tail

theorem Context.actions (h : Context F m s n ds) (owned : Checked ds s.owned)
    (exits : Checked ds (s.exits.map exitSlot))
    (locations : ∀ u ∈ s.exits, u.2 = .loc (atSlot (exitSlot u))) :
    m.actions = Memory.interleaveExits s.owned s.exits := by
  simp only [Memory.actions,h.scopes]
  congr 1
  · apply List.filter_eq_self.mpr
    intro j mem
    obtain ⟨b,seen,live⟩ := (owned.mem mem).live h
    simp [seen,live,show (Phase.live != Phase.ended) = true from rfl]
  · apply List.filter_eq_self.mpr
    intro u mem
    obtain ⟨b,seen,live⟩ := (exits.mem (List.mem_map_of_mem mem)).live h
    rw [locations u mem]
    simp [atSlot,seen,live,show (Phase.live != Phase.ended) = true from rfl]

def returning := [Instr.jump .ret,.leave,.endCall "main" .int]

def Return (p : Program) (api : Protocol α) (s : Scope) (n : Nat) (ds : List (Asset α))
    (answer : Int) :=
  Contract p api → ∀ γ m, Context api.family m s n ds →
    iprop(heap γ m ∗ Wallet api.family γ ds ⊢
      wp p (.live returning [.num answer] m) [] (post answer))

theorem Return.prove (owned : Checked ds s.owned)
    (exits : Checked ds (s.exits.map exitSlot))
    (locations : ∀ u ∈ s.exits, u.2 = .loc (atSlot (exitSlot u)))
    (finish : Finish p api s n ds [] (Memory.interleaveExits s.owned s.exits) answer) :
    Return p api s n ds answer := by
  intro spec γ m h
  refine To.wp ?_ (finish spec γ m h (by simp [GoneSlots]))
  refine To.step (u := .live [.leave,.jump .ret,.endCall "main" .int] [.num answer] m)
    rfl rfl (Segment.one ?_ rfl)
  change [State.live (cleanupCode m ++ [.jump .ret,.endCall "main" .int]) [.num answer] m] = _
  simp [cleanupCode,h.actions owned exits locations,close]

end Theseus.Framework.Borrowed

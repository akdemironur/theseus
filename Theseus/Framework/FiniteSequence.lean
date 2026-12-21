import Theseus.Framework.FiniteAPI

/-! Compose all calls in a client-selected list. Results accumulate on
    the value stack, last first. The call expressions use the actual
    argument lookup. The operation table has no access to the caller
    stack, frame, generation or continuation. -/
namespace Theseus.Framework.Finite
open Logic Logic.Source
variable {S A : Type} {p : Program} {name id : String} {n z r : Int}

def calls (id : String) (i j : Info) (names : List String) : Code :=
  names.map fun key => .eval (.call i (refName key) [.var j id])

def pushes (results : List Int) (vs : Stack) : Stack :=
  results.foldl (fun out x => .num x :: out) vs

theorem Direct.enter (h : Direct p name n z r) (u : Slot id) (i j : Info) :
    Eval p (.call i (refName name) [.var j id]) (u.atValue n) (.num r) (u.atValue z) := by
  have canon : Canonical (u.atValue n) u.addr n := by
    apply (u.access n).canonical
    unfold Slot.cell
    rw [u.shape]
    rfl
  intro k vs
  refine To.compose Arguments.call1 (To.compose (Eval.var (m := u.atValue n) u.get _ _) ?_)
  have run := h (u.access n) canon i k vs
  rw [u.overwrite] at run
  exact run

variable {m : Model S A}

theorem Provider.prefix (h : Provider m p) (xs : List A) (ok : xs ⊆ m.actions)
    (s : S) (valid : s ∈ m.states) (u : Slot id) (i j : Info) (k : Code) (vs : Stack) :
    To p (.live (calls id i j (xs.map m.name) ++ k) vs (u.atValue (m.code s)))
      (.live k (pushes (m.run s xs).2 vs) (u.atValue (m.code (m.run s xs).1))) := by
  induction xs generalizing s vs with
  | nil => exact .refl
  | cons a xs ih =>
    have pair := List.cons_subset.mp ok
    have closure := h.sound.total a pair.1 s valid
    have next := Direct.enter (h.step a pair.1 s valid) u i j
    exact To.compose (next _ _) (ih pair.2 _ closure.1 _)

def Model.program (m : Model S A) (xs : List A) :=
  m.create :: xs.map m.name ++ [m.release]

def Model.results (m : Model S A) (xs : List A) :=
  let run := m.run m.initial xs
  m.created :: run.2 ++ [m.released run.1]

theorem Provider.lifecycle (h : Provider m p) (xs : List A) (ok : xs ⊆ m.actions)
    (u : Slot id) (i j : Info) (k : Code) (vs : Stack) :
    To p (.live (calls id i j (m.program xs) ++ k) vs (u.atValue m.raw))
      (.live k (pushes (m.results xs) vs) (u.atValue m.raw)) := by
  have last := h.sound.invariant xs ok m.initial h.sound.initial
  simp only [Model.program,Model.results,calls,List.map_cons,List.map_append,List.cons_append,
    List.append_assoc,pushes,List.foldl_cons,List.foldl_append]
  refine To.compose (Direct.enter h.create u i j _ _) ?_
  refine To.compose (h.prefix xs ok m.initial h.sound.initial u i j _ _) ?_
  exact Direct.enter (h.release _ last) u i j k _

open Iris Iris.BI
local bi (IProp CppGF)

/-- One initialized cell suffices for every finite sequence. Returning
    the exact input store proves zero net additional slots, includes
    all unrelated storage and preserves the original generation. -/
theorem Provider.owned (h : Provider m p) (xs : List A) (ok : xs ⊆ m.actions)
    (γ : GName) (mem : Memory) (a : Addr) (g : Nat)
    (lookup : mem.lookup id = .ok (.loc a)) (shape : Canonical mem a m.raw)
    (room : mem.blocks.size ≤ 2^31)
    (i j : Info) (k : Code) (vs : Stack) (R : Assertion) :
    Triple γ p (.live (calls id i j (m.program xs) ++ k) vs mem)
      mem iprop(point γ a g m.raw ∗ R) k (pushes (m.results xs) vs)
      (fun e out w => iprop((⌜e = .fall ∧ out = mem ∧ w = [] ∧ out.blocks.size ≤ 2^31⌝ ∗
        point γ a g m.raw) ∗ R)) := by
  apply Triple.frame
  apply Triple.inspect (agreement γ mem a g m.raw)
  rintro ⟨b,live,rfl⟩
  let u : Slot id := ⟨mem,a,b,m.raw,lookup,live,shape b live⟩
  have steps := h.lifecycle xs ok u i j k vs
  rw [show u.atValue m.raw = mem from u.current] at steps
  refine Triple.lift (e := .fall) (m' := mem) (v := []) steps ?_
  iintro ⟨W,H⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl,room⟩

end Theseus.Framework.Finite

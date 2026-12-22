import Spec

noncomputable section
namespace App
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

private def argId := (program.funcs[0]!.params[1]!).id
private def arg (q : Option Nat) := Method.Arg.pointer argId (address q)
private def readPointer : Expr :=
  .cast ⟨.ptr .int, .prvalue, "release.cpp:3:16"⟩ "LValueToRValue"
    (.var ⟨.ptr .int, .lvalue, "release.cpp:3:16"⟩ argId)
private def deletion : Expr :=
  .deleteObj ⟨.void, .prvalue, "release.cpp:3:9"⟩ false readPointer
private def inside (a : Addr) (q : Option Nat) (m : Memory) :=
  Method.body "Retirer" a (arg q) m

variable {m : Memory} {a : Addr} {b : Block} {q : Option Nat}

private theorem body (recv : Method.Direct m a b "Retirer") (owned : Unique.Target m q) :
    Eval program deletion (inside a q m) .unit (inside a q (dispose m q)) := by
  have read : Eval program readPointer (inside a q m) (.ptr (address q)) (inside a q m) :=
    Method.pointer recv.runtime
  cases q with
  | none =>
    cpp_inspect -- @3 before
    exact Dynamic.delete_null read
  | some j =>
    obtain ⟨cell, alloc, plain⟩ := owned
    have lt := (Array.getElem?_eq_some_iff.mp alloc.present).choose
    have alloc' : Allocation (inside a (some j) m) j cell (.dynamic false) .int 1 :=
      { alloc with present := (Method.prior lt).trans alloc.present }
    have commute : inside a (some j) (dispose m (some j)) =
        Dynamic.released (inside a (some j) m) j := by
      simp [inside, arg, dispose, Dynamic.released, Method.frame, Method.Arg.attach,
        Memory.enter, Array.setIfInBounds, Array.set_push, lt, Nat.lt_succ_of_lt lt, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt)]
    rw [commute]
    cpp_inspect -- @3 before
    exact Dynamic.delete read alloc' plain (fun _ => rfl)

private theorem invoke (recv : Method.Direct m a b "Retirer") (live : b.phase = .live)
    (owned : Unique.Target m q) {i : Info} {order : List Nat} {args rest : Stack} {k : Code}
    (hd : gather order args = ([.ptr a, .ptr (address q)], rest)) (normal : Object.Ordinary k)
    (room : m.blocks.size + 2 ≤ 2^31) :
    To program (.live (.invoke i symbol order :: k) args m) (.live k (.unit :: rest) (afterCall m q)) := by
  refine (Method.enter_checked (cls := "Retirer") (arg := arg q) (barrier := true)
    (result := .void) (code := .seq [.block [.eval deletion]])
    rfl rfl (normal _ _) recv.runtime room trivial recv.mostDerived
    (recv.checkCall (.inl live)) recv.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine (Exec.discard (body recv owned) _ _).trans ?_
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: rest)
    (Method.frame "Retirer" a (arg q) (dispose m q))) rfl rfl ?_
  exact Method.leave.trans (Segment.one rfl rfl)

private theorem update (rt : m.constantFloor = none) (owned : Unique.Target m q)
    (γ : GName) (x : Int) :
    heap γ m ∗ required γ x q ⊢ |==> heap γ (afterCall m q) := by
  have pad : heap γ (dispose m q) ⊢ heap γ (afterCall m q) := by
    apply heap.transport _ (by cases q <;> exact rt)
    intro j c present
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp present).choose 2).trans present
  cases q with
  | none =>
    change heap γ m ⊢ heap γ (afterCall m none) at pad
    iintro ⟨H,-⟩
    imodintro
    iapply pad $$ H
  | some j =>
    obtain ⟨cell, alloc, plain⟩ := owned
    have release : heap γ m ∗ required γ x (some j) ⊢ |==> heap γ (dispose m (some j)) := by
      cpp_inspect -- @3 before
      exact Dynamic.reclaim (xs := [x]) (g := 0) alloc rt
    iintro H
    imod release $$ H with H
    imodintro
    iapply pad $$ H

theorem result : Claim program := by
  intro m a b q recv live owned i order args rest k hd normal room start out
  have run := invoke (i := i) recv live owned hd normal room
  have frame : ∀ j, j < m.blocks.size → q ≠ some j → out.blocks[j]? = m.blocks[j]? := by
    intro j lt other
    cases q with
    | none => exact Object.holes_at lt 2
    | some n =>
      have bound : j < (Dynamic.released m n).blocks.size := by rwa [Dynamic.released_size]
      exact (Object.holes_at bound 2).trans
        (Dynamic.released_other m (fun eq => other (congrArg some eq.symm)))
  have separate : q ≠ some a.block := by
    rintro rfl
    obtain ⟨c, alloc, _⟩ := owned
    cases Option.some.inj (Option.some.inj (alloc.present.symm.trans recv.present))
    have bad := alloc.ty
    rw [recv.ty] at bad
    contradiction
  have kept : Method.Direct out a b "Retirer" :=
    recv.transport (frame _ (Array.getElem?_eq_some_iff.mp recv.present).choose separate)
      (by cases q <;> exact recv.runtime)
  refine ⟨run, kept, frame, ?_, ?_⟩
  · intro j eq
    subst q
    obtain ⟨cell, alloc, _⟩ := owned
    have bound := (Array.getElem?_eq_some_iff.mp alloc.present).choose
    have gone : out.blocks[j]? = some none :=
      (Object.holes_at (by rwa [Dynamic.released_size] : j < (Dynamic.released m j).blocks.size) 2).trans
        (Dynamic.released_at alloc.present)
    cpp_inspect -- @3 after
    exact ⟨gone, by simp [Memory.load, Memory.element, Memory.storageAt, gone, alloc.nz]⟩
  · intro γ x F
    apply Rule.frame
    refine Rule.lift (exit := .value .unit) (out := out) run ?_
    iintro H
    imod update recv.runtime owned γ x $$ H with H
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,rfl⟩

end App

namespace App.Witness
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def object : Block :=
  {storage := .auto, ty := some (.record "Retirer"), size := 1, cells := ∅, fill := .uninit}
def base : Memory := {blocks := #[none, some object]}
def memory := Dynamic.install base (Dynamic.scalar 17)
def receiver : Addr := ⟨1,0⟩

theorem fresh : Dynamic.Allocated base memory false 1 (some [17]) :=
  Dynamic.scalar_allocated 17 (by decide) rfl

/-- A live loan is insufficient even for this one valid scalar allocation. -/
theorem loanOnly :
    ¬ ∀ γ, iprop(heap γ memory ∗ slice γ ⟨2,0⟩ 0 [17] ⊢ |==> heap γ (Dynamic.released memory 2)) :=
  fresh.borrow_cannot_delete

theorem actual (q : Option Nat) (admitted : q = none ∨ q = some 2) :
    To program
      (.live [.invoke ⟨.void,.prvalue,"release.cpp:8:5"⟩ symbol [0,1]]
        [.ptr (address q), .ptr receiver] memory)
      (.live [] [.unit] (afterCall memory q)) := by
  have direct : Method.Direct memory receiver object "Retirer" :=
    ⟨by decide, rfl, by decide, rfl, .inl rfl, rfl, rfl, rfl, rfl⟩
  have target : Unique.Target memory q := by
    rcases admitted with rfl|rfl
    · trivial
    · exact Unique.Target.fresh fresh
  exact (result memory receiver object q direct rfl target _ [0,1] _ [] []
    rfl (fun _ _ => rfl) (by decide)).1

theorem nullKeeps : (afterCall memory none).blocks[2]? = memory.blocks[2]? := rfl
theorem released : (afterCall memory (some 2)).blocks[2]? = some none := rfl
end App.Witness

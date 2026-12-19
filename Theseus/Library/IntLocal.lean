import Theseus.Library.Queue.ClientArray
import Theseus.Logic.IndexedRules

/-! A scalar automatic with a stable initializer expression. Its name is
already in scope during evaluation, though its lifetime has yet to start. -/
namespace Theseus.Logic.Indexed.Automatic.Site

variable {s : Site} {e : Expr} {p : Program} {z y : Int} {b : Block}
  {i j : Info}

theorem initInt (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2^31)
    (value : Eval p e (s.install s.reservedInt) (.num z) (s.install s.reservedInt))
    (plain : ∀ i a, e ≠ .cleanup i a) :
    Exec p (.seq [.decl ⟨s.id,.int,false⟩ e]) s.before (s.install (s.liveInt z)) := by
  intro k vs
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval e :: .initLocal e.info ⟨s.id,.int,false⟩ s.addr :: k)
    vs (s.install s.reservedInt)) ?_ rfl ?_
  · have small : ¬2147483648 ≤ s.blocks.size := Nat.not_le_of_lt room
    change [startLocal ⟨s.id,.int,false⟩ e k vs s.before] = _
    cases e <;> first | exact (plain _ _ rfl).elim |
      (simp [startLocal,arrayType,Memory.reserveLocal,Memory.reserve,before,small]; rfl)
  · refine (value _ _).trans (Arguments.initInt ?_)
    simp [Memory.initScalar, Memory.element, Memory.storageAt, addr, nz, reservedInt,
      Bind.bind, Except.bind, Pure.pure, Except.pure, install, liveInt,
      Array.setIfInBounds, Array.set_push]

theorem name (s : Site) (b : Block) : (s.install b).lookup s.id = .ok (.loc s.addr) := by
  simp [install,Memory.lookup,List.lookup]
  rfl

theorem intSlot (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none) :
    Slot (s.install (s.liveInt z)) s.addr (s.liveInt z) 0 .int .live (.num z) :=
  ⟨nz,s.present _,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime⟩

theorem readInt (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none) :
    Eval p (.cast i "LValueToRValue" (.var j s.id)) (s.install (s.liveInt z))
      (.num z) (s.install (s.liveInt z)) :=
  eval_read (Eval.var (s.name _)) (intSlot nz runtime) (by intro eq; cases eq)

theorem writeInt (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none)
    (rhs : Eval p e (s.install (s.liveInt z)).enter (.num y) (s.install (s.liveInt z)).enter) :
    Exec p (.block [.eval (.binary i "=" (.var j s.id) e)])
      (s.install (s.liveInt z)) (s.install (s.liveInt y)) := by
  let mem := s.install (s.liveInt z)
  have slot : Slot mem.enter s.addr (s.liveInt z) 0 .int .live (.num z) :=
    (intSlot nz runtime).transport rfl runtime
  have look : mem.enter.lookup s.id = .ok (.loc s.addr) := s.name (s.liveInt z)
  have same : put mem.enter s.addr (s.liveInt z) (.num y) = (s.install (s.liveInt y)).enter := by
    simp [put,mem,install,addr,Array.setIfInBounds,Array.set_push,Memory.enter,liveInt,reservedInt]
    rfl
  have write := eval_assign (i := i) rhs (Eval.var (i := j) look) slot
  rw [same] at write
  intro k vs
  exact Arguments.block.trans ((Exec.discard write _ _).trans (To.leave rfl))

end Theseus.Logic.Indexed.Automatic.Site

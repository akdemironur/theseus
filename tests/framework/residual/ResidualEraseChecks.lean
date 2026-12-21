import ResidualEraseRun
import ResidualEraseCaller

noncomputable section
namespace ResidualCases.Erase
open Theseus Framework Framework.Buffer Framework.Residual Logic Logic.Indexed
open InvokeCases Iris Iris.BI
local bi (IProp CppGF)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem directMain : VerifiedMain erase (· = 17) (fun _ => False) := caller direct
theorem normalizedMain : VerifiedMain erase (· = 17) (fun _ => False) := caller normalized
theorem specializedMain : VerifiedMain erase (· = 17) (fun _ => False) := caller specialized

/-- Count zero works even at the end of an allocated buffer. This cut
needs no cell permission. Both parameter slots retire and the entire
caller prefix, including the buffer block itself, stays unchanged. -/
def EmptyCall : Prop :=
  ∀ {m : Memory} {a : Addr} {n : Nat} {i : Info} {order : List Nat} {args vs : Stack} {k : Code},
    Range m a n → gather order args = ([.ptr (advance a n),.num 0],vs) →
    m.blocks.size + 2 ≤ 2^31 →
    ∀ (P : Logic.Assertion) (w : Word) (Φ : Post),
      (∀ out, Footprint m out (advance a n) 2 →
        (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) →
        P ⊢ wp erase (.live k (.unit :: vs) out) w Φ) →
      P ⊢ wp erase (.live (.invoke i target.key order :: k) args m) w Φ

theorem emptyWith (start : Guard) : EmptyCall := by
  intro m a n i order stack vs k r gathered room P w Φ next
  have endRange : Range m (advance a n) 0 := r.sub (by omega)
  let c : Input := ⟨0,m,advance a n,0,0,endRange⟩
  have entry : Frame m m (withArgs m data.id count.id c.base 0) c.base 2
      (args data.id count.id c.base 0) := by
    have first : Frame m m (withData m data.id c.base) c.base 1 [[argData data.id c.base]] :=
      (Frame.start endRange).enter.allocate rfl
    exact first.allocate rfl
  have none : Values c m (state [] 0) := by
    change Values c m []
    intro j x h
    simp at h
  apply To.wp (Buffer.invoke target (data := data.id) (len := count.id) rfl rfl rfl
    (by decide) room endRange gathered)
  apply To.wp Arguments.block
  refine start (b := false) (evaluates c [] 0 _ _ _ entry.enter none) rfl ?_
  apply To.wp (To.leave entry.enter.noDtor)
  apply To.wp (Buffer.leave entry.enter.leave (by decide) _)
  let f := entry.enter.leave.leave
  exact next _ f.visible (fun j lt => (f.same j lt).symm)

theorem emptyDirect : EmptyCall := emptyWith directGuard
theorem emptyTable : EmptyCall := emptyWith tableGuard

/-- Mutate only the body row. The written index would use the original
count, so the first active iteration could try to write one past the end. -/
def stale : List Row := eraseRows.set 1 (.enter (commands.tail.map Instr.exec))

private def beginsWithDecrement : Option (List State) → Bool
  | some [.live (.exec (.eval (.unary _ "--" false _)) :: _) _ _] => true
  | _ => false

theorem changed (k : Code) (vs : Stack) (m : Memory) :
    interpret erase eraseSites 1 k vs m ≠ resumeAt stale 1 k vs m := by
  intro h
  exact Bool.noConfusion (show true = false from congrArg beginsWithDecrement h)

theorem rejected : stale.length = 2 ∧ stale[0]? = eraseRows[0]? ∧
    specialize erase eraseSites ≠ some stale :=
  ⟨rfl,rfl,fun h => changed [] [] {} (sound h 1 _ _ _)⟩

theorem missingDecrement (xs : List Int) :
    (state xs xs.length)[xs.length]? = none := by
  rw [show state xs xs.length = xs from (Invoke.suffix 0).start xs]
  exact List.getElem?_eq_none (Nat.le_refl _)

theorem wrongExit : ¬ (∀ xs : List Int, 0 < xs.length → state xs xs.length = state xs 0) := by
  intro bad
  exact (by decide : ([7] : List Int) ≠ [0]) (bad [7] (by decide))

theorem unpaid {m out : Memory} {a : Addr} (short : out.blocks.size < m.blocks.size + 2) :
    ¬ Footprint m out a 2 := fun f => (Nat.ne_of_lt short) f.size

theorem stillLive {m out : Memory} {a : Addr} (b : Block)
    (live : out.blocks[m.blocks.size+1]? = some (some b)) : ¬ Footprint m out a 2 := by
  intro f
  have size := f.size
  cases live.symm.trans (f.retired _ (by omega) (by omega))

#print axioms directMain
#print axioms normalizedMain
#print axioms specializedMain
#print axioms emptyDirect
#print axioms emptyTable
#print axioms changed
#print axioms rejected
#print axioms missingDecrement
#print axioms wrongExit
#print axioms unpaid
#print axioms stillLive

end ResidualCases.Erase
end

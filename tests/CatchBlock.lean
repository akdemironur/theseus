import Theseus.Library.CatchBlock

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open Iris Iris.BI
local bi (IProp CppGF)

-- A catch that resumes after a read-only handler. Its body can leave
-- behind any number of retired observer slots. The caller recovers the
-- frame and neither the parameter nor the exception remains allocated.
example {p : Program} {m out final : Memory} {j d n : Nat} {x : Int} {id : String}
    {ss : List Stmt} {k : Code} {vs : Stack} {w : Word} {Φ : Post} {γ : GName}
    {W : Nat → Prop} {R : Assertion}
    (fresh : m.blocks.size ≤ j) (nz : j ≠ 0) (rt : m.constantFloor = none)
    (present : out.blocks[j]? = some (some (Dynamic.Rollback.errorBlock x)))
    (extend : Added m.enter out d W (Eq j)) (space : out.blocks.size < 2^31)
    (free : held (Catch.object j) k = false)
    (run : To p (.live (ss.map Instr.exec ++ Catch.finish j k) vs (Catch.active m out id x))
      (.live (Catch.finish j k) vs final))
    (step : Changes (Catch.active m out id x) final n (fun _ => False))
    (next : ∀ after, Added m after (d+1+n) W (fun _ => False) →
      heap γ after ∗ R ⊢ wp p (.live k vs after) w Φ) :
    heap γ out ∗ Catch.rights γ j x ∗ R ⊢ wp p
      (.live (.propagate (Catch.object j) :: .drop :: .leave ::
        .handler (Catch.arm id ss) vs :: k) vs out) w Φ := by
  apply To.wp (Catch.enter extend.scopes present nz space
    (id := id) (ss := ss) (vs := vs) (k := k) rfl)
  apply To.wp run
  apply To.wp (Catch.exit present step free)
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  have keep : heap γ (Catch.active m out id x) ⊢ heap γ final :=
    heap.transport (fun _ _ atOld =>
      (step.same _ (Array.getElem?_eq_some_iff.mp atOld).choose _root_.id).trans atOld)
      (step.runtime (Catch.runtime rt))
  apply BIBase.Entails.trans _ wp_update
  iintro ⟨H,E,F⟩
  imod Catch.ticket (id := id) (x := x) (out := out) (by omega) rt $$ H with ⟨H,L⟩
  ihave H := keep $$ H
  imod Catch.consume nz rt present step $$ [$H $L $E] with H
  imodintro
  iapply next _ (Catch.balance extend fresh present step) $$ [$H $F]

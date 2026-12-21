import tests.framework.pure.Sites
import Theseus.Framework.DispatchMode
import Theseus.Framework.IntegralRead

/-! This arm instantiates the reader with the native bodies. Reader.binary
requires the ordinary operand plan as well as the operation's safety proof.
The narrow results, exact write and projected method rule are unchanged. -/
namespace Theseus.Tests.PureSites.Dispatched
open Logic Framework Framework.Integral Library.Integral

theorem advance {p : Program} (link : Header.Linked increment p) {x : Int} (valid : Fits x) :
    Write p "next_code" x
      (if x = 2147483647 then -2147483648 else x+1)
      (if x = 2147483647 then -2147483648 else x+1) := by
  cpp_enter using link
  refine WriteBody.next (x := if x = 2147483647 then -2147483648 else x+1)
    (Store.assign ?_) (WriteReturn.ret Logic.Source.Reads.param rfl rfl)
  let d := Reader.scalar p (Logic.Source.single "d0" x)
  apply Reader.identity d
  have converted : Width.i32.image (Width.u32.result (Width.u32.image x + 1)) =
      (if x = 2147483647 then -2147483648 else x+1) := by cpp_pure [valid]
  refine Reader.cast d .i32 rfl ?_ converted
  refine Reader.binary d .add .u32 (x := Width.u32.image x) (y := 1) rfl
    ⟨rfl,rfl,rfl⟩ ?_ (Logic.Source.Reads.lit rfl) True.intro rfl
  apply Reader.identity d
  exact Reader.cast d .u32 rfl Logic.Source.Reads.param rfl

theorem referenceSpec {x : Int} (valid : Fits x) :
    RefSpec incrementProgram "next_code" x
      (if x = 2147483647 then -2147483648 else x+1)
      (if x = 2147483647 then -2147483648 else x+1) :=
  fun γ i k vs m a g _ => (advance referenceLink valid).spec γ i k vs m a g

theorem adjust {p : Program} (link : Header.Linked adjustment p)
    (c : Projection) (a : Addr) (g : Nat) {x n : Int} (fits : Fits (n-x)) :
    Output (operation.link link) (amount.link link) c a g x n (n-x)
      (if n-x = -1 then 0 else 1) := by
  refine Output.prove rfl rfl rfl ?_
  refine OutputBody.assign (v := n-x) (by decide) ?_ ?_
  · let d := Reader.places p [(.localVar "d0",n),(.field "d1",x)]
    apply Reader.identity d
    have converted : Width.i32.image
        (Width.u64.result (Width.u64.image n - Width.u64.image x)) = n-x := by cpp_pure [fits]
    refine Reader.cast d .i32 rfl ?_ converted
    refine Reader.binary d .sub .u64 (x := Width.u64.image n) (y := Width.u64.image x)
      rfl ⟨rfl,rfl,rfl⟩ ?_ ?_ True.intro rfl
    · apply Reader.identity d
      refine Reader.cast d .u64 (x := n) rfl ?_ rfl
      exact Read.variable (by simp)
    · apply Reader.identity d
      refine Reader.cast d .u64 (x := x) rfl ?_ rfl
      exact Read.member (by simp)
  · let d := Reader.places p [(.localVar "d0",n-x)]
    let b : Int := if n-x = -1 then 0 else 1
    have boolFits : Width.i32.Representable b := by
      simp only [b, Width.Representable, Fits]
      split <;> decide
    have widen : Width.i64.Representable (n-x) := by cpp_pure [fits]
    have safe : Width.i64.Safe (n-x+1) := by cpp_pure [fits]
    refine OutputReturn.ret (v := b) ?_ rfl rfl
    apply Reader.identity d
    refine Reader.cast d .i32 rfl ?_ ((Width.id_iff _).mpr boolFits)
    apply Reader.identity d
    refine Reader.truth d (x := n-x+1) ?_ (by unfold b; split <;> split <;> omega)
    refine Reader.binary d .add .i64 (x := n-x) (y := 1) rfl ⟨rfl,rfl,rfl⟩
      ?_ (Read.lit rfl) safe rfl
    apply Reader.identity d
    refine Reader.cast d .i64 rfl ?_ ((Width.id_iff _).mpr widen)
    exact Read.variable (by simp)

theorem methodSpec (c : Projection) (a : Addr) (g : Nat) {x n : Int} (fits : Fits (n-x)) :
    Output (operation.link methodLink) (amount.link methodLink) c a g x n (n-x)
      (if n-x = -1 then 0 else 1) :=
  adjust methodLink c a g fits

end Theseus.Tests.PureSites.Dispatched

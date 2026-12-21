import tests.framework.pure.Sites
import tests.framework.pure.Replay
import Theseus.Framework.IntegralRead

/-! This arm instantiates the reader with the native bodies. Reader.binary
requires the ordinary operand plan as well as the operation's safety proof.
The narrow results, exact write and projected method rule are unchanged. -/
namespace Theseus.Tests.PureSites.Certified
open Logic Framework Framework.Integral Library.Integral Library.Queue Library.Circular

theorem advance {p : Program} (link : Header.Linked increment p) {x : Int} (valid : Fits x) :
    Write p "next_code" x
      (if x = 2147483647 then -2147483648 else x+1)
      (if x = 2147483647 then -2147483648 else x+1) := by
  cpp_enter using link
  refine WriteBody.next (x := if x = 2147483647 then -2147483648 else x+1)
    (Store.assign ?_) (WriteReturn.ret Logic.Source.Reads.param rfl rfl)
  let d := Reader.scalar p (Logic.Source.single "d0" x)
  apply Reader.identity d
  refine Reader.cast d .i32 rfl ?_ (Trace.next valid)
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
    refine Reader.cast d .i32 rfl ?_ (Trace.offset fits)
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
    have widen : Width.i64.Representable (n-x) := by
      simp only [Width.Representable, Fits] at *
      omega
    refine OutputReturn.ret (v := b) ?_ rfl rfl
    apply Reader.identity d
    refine Reader.cast d .i32 rfl ?_ ((Width.id_iff _).mpr boolFits)
    apply Reader.identity d
    refine Reader.truth d (x := n-x+1) ?_ (by unfold b; split <;> split <;> omega)
    refine Reader.binary d .add .i64 (x := n-x) (y := 1) rfl ⟨rfl,rfl,rfl⟩
      ?_ (Read.lit rfl) (Trace.stepSafe fits) rfl
    apply Reader.identity d
    refine Reader.cast d .i64 rfl ?_ ((Width.id_iff _).mpr widen)
    exact Read.variable (by simp)

theorem methodSpec (c : Projection) (a : Addr) (g : Nat) {x n : Int} (fits : Fits (n-x)) :
    Output (operation.link methodLink) (amount.link methodLink) c a g x n (n-x)
      (if n-x = -1 then 0 else 1) :=
  adjust methodLink c a g fits

theorem queueSpec {p : Program} {s : Site} {m : Memory} {q : Buffer Int}
    {n : Nat} {xs : List Int} (link : Header.Linked library p)
    (inside : Inside m s q) (rep : Represents q n xs) (limit : n ≤ 1073741824) :
    QueueVC p m q :=
  queue Trace.queueBound link inside rep limit

end Theseus.Tests.PureSites.Certified

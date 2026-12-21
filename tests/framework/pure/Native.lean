import tests.framework.pure.Sites
import Theseus.Framework.IntegralMode

/-! Independent control using the existing range and cast tactics, before
introducing any optional certificates. -/
namespace Theseus.Tests.PureSites.Native
open Logic Framework Library.Integral Library.Queue Library.Circular

theorem advance {p : Program} (link : Header.Linked increment p) {x : Int} (valid : Fits x) :
    Write p "next_code" x
      (if x = 2147483647 then -2147483648 else x+1)
      (if x = 2147483647 then -2147483648 else x+1) := by
  cpp_verify using link

theorem referenceSpec {x : Int} (valid : Fits x) :
    RefSpec incrementProgram "next_code" x
      (if x = 2147483647 then -2147483648 else x+1)
      (if x = 2147483647 then -2147483648 else x+1) :=
  fun γ i k vs m a g _ => (advance referenceLink valid).spec γ i k vs m a g

theorem adjust {p : Program} (link : Header.Linked adjustment p)
    (c : Projection) (a : Addr) (g : Nat) {x n : Int} (fits : Fits (n-x)) :
    Output (operation.link link) (amount.link link) c a g x n (n-x)
      (if n-x = -1 then 0 else 1) := by
  cpp_verify

theorem methodSpec (c : Projection) (a : Addr) (g : Nat) {x n : Int} (fits : Fits (n-x)) :
    Output (operation.link methodLink) (amount.link methodLink) c a g x n (n-x)
      (if n-x = -1 then 0 else 1) :=
  adjust methodLink c a g fits

theorem bound : Bound := by
  intro n h i head count limit
  omega

theorem queueSpec {p : Program} {s : Site} {m : Memory} {q : Buffer Int}
    {n : Nat} {xs : List Int} (link : Header.Linked library p)
    (inside : Inside m s q) (rep : Represents q n xs) (limit : n ≤ 1073741824) :
    QueueVC p m q :=
  queue bound link inside rep limit

end Theseus.Tests.PureSites.Native

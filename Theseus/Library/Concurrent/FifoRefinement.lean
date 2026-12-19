import Theseus.Library.Concurrent.FifoClient
import Theseus.Library.Concurrent.Adequacy

/-! Relate every prefix, including a suspended owner or a delayed reply,
to the invocation and return protocol and to a legal delivery order. -/
namespace Theseus.Library.Concurrent

def Machine.log {O A : Type} : Machine O A → Log O A
  | .boot _ | .setup _ => []
  | .running s => s.log
  | .finish h _ _ => h

namespace FIFO
variable {p : Program} {cfg : Setup.Config} {ops : Bool → List Op}
    {r : Resources (List Int)} {b : Machine Op Answer} {h : Log Op Answer}
    {es : List Race.Event} {u : State}

theorem trace (proof : Verified p (source cfg ops) (model cfg.n) r (Result cfg.n))
    (path : Path p (source cfg ops) (.boot (initial p)) b) :
    ∃ ws xs, Trace (source cfg ops) (model cfg.n) ws b.log xs := by
  cases b with
  | boot | setup => exact ⟨_,_,.empty⟩
  | running s =>
    obtain ⟨⟨xs,tr,_⟩,_⟩ := proof.prefix path
    exact ⟨_,xs,tr⟩
  | finish h es u =>
    obtain ⟨ws,xs,tr,_⟩ := proof.joined path
    exact ⟨ws,xs,tr⟩

def Refines (n : Nat) (h : Log Op Answer) :=
  ∃ xs, History.Schedule n (project h) [] xs ∧ History.Protocol (project h) ∧
    xs.length ≤ n ∧ History.Linearizes n (project h) [] xs ∧
    ∃ l d q, History.Legal n [] l xs ∧ History.Explains (project h) l ∧
      History.Placed (project h) l ∧ History.Conserved n l xs d q

theorem refinement (proof : Verified p (source cfg ops) (model cfg.n) r (Result cfg.n))
    (path : Path p (source cfg ops) (.boot (initial p)) b) :
    Refines cfg.n b.log := by
  obtain ⟨_,xs,tr⟩ := trace proof path
  exact ⟨xs,(history tr).1,(history tr).2,capacity tr,linearizes tr,conservation tr⟩

theorem Refines.visible {n : Nat} (refined : Refines n h) :
    ∃ xs, History.Linearizes n (History.visible (project h)) [] xs := by
  obtain ⟨xs,_,_,_,explanation,_⟩ := refined
  exact ⟨xs,History.visible_iff.mpr explanation⟩

theorem completed (proof : Verified p (source cfg ops) (model cfg.n) r (Result cfg.n))
    (path : Path p (source cfg ops) (.boot (initial p)) (.finish h es u)) :
    (∀ t, h.filterMap (callFor t) = ops t) ∧
    (∀ i op, History.Event.call i op ∈ project h → ∃ a, History.Event.ret i a ∈ project h) := by
  obtain ⟨_,_,tr,done⟩ := proof.joined path
  exact ⟨scripts tr done,fun _ _ => joined tr done⟩

end FIFO
end Theseus.Library.Concurrent

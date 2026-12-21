import Theseus.Framework.AlgorithmInvocation
import Theseus.Logic.WordSegment

/-! Specialization expressions with three stable arguments. The
reference parameters need not be pointers, and no argument is dropped.
Only six ordinary permutations exist for this profile. -/
noncomputable section
namespace Theseus.Framework.Algorithm.Count
open Library Logic Logic.Indexed RollbackTrace Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {p : Program} {d : Dict} {w : Range d} {m : Memory}
  {i : Info} {a b c : Expr} {k : Code} {vs : Stack} {xs : List Int}

theorem Spec.apply (spec : Spec p d) (h : Inputs w m xs) (phase : Object.Ordinary k)
    (left : Eval p a m (.loc w.it.loc) m) (right : Eval p b m (.loc w.stop.loc) m)
    (key : Eval p c m (.num w.key) m) :
    Rule γ p (.live (.eval (.specialization i d.name [a,b,c]) :: k) vs m)
      m (borrowed γ w w.first xs) k vs (result γ w m xs) := by
  have dispatch : To p (.live (.eval (.specialization i d.name [a,b,c]) :: k) vs m)
      (.live (.eval (.call i d.name [a,b,c]) :: k) vs m) := Segment.one rfl rfl
  intro hist post frame next
  have all : ∀ order, order.Perm [a,b,c].zipIdx →
      iprop(heap γ m ∗ borrowed γ w w.first xs ∗ frame ⊢
        wp p (.live (callCode i d.name order ++ k) vs m) hist post) := by
    intro order perm
    have mem := mem_permutations_iff.mpr perm
    change order ∈ [[(a,0),(b,1),(c,2)],[(b,1),(a,0),(c,2)],[(b,1),(c,2),(a,0)],
      [(a,0),(c,2),(b,1)],[(c,2),(a,0),(b,1)],[(c,2),(b,1),(a,0)]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have invoke := spec.count (γ := γ) (vs := vs) w xs h phase i
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · apply To.wp (left _ _); apply To.wp (right _ _); apply To.wp (key _ _)
      exact invoke _ _ rfl hist post frame next
    · apply To.wp (right _ _); apply To.wp (left _ _); apply To.wp (key _ _)
      exact invoke _ _ rfl hist post frame next
    · apply To.wp (right _ _); apply To.wp (key _ _); apply To.wp (left _ _)
      exact invoke _ _ rfl hist post frame next
    · apply To.wp (left _ _); apply To.wp (key _ _); apply To.wp (right _ _)
      exact invoke _ _ rfl hist post frame next
    · apply To.wp (key _ _); apply To.wp (left _ _); apply To.wp (right _ _)
      exact invoke _ _ rfl hist post frame next
    · apply To.wp (key _ _); apply To.wp (right _ _); apply To.wp (left _ _)
      exact invoke _ _ rfl hist post frame next
  apply dispatch.wp
  apply wp_call_orders
  intro t step
  cases step with
  | call => exact all _ (.refl _)
  | callOrder _ order => exact all _ order.1

theorem Operations.evaluate {cursor : Block} (ops : Operations p d) (ok : Accepted p d)
    (h : Suffix w m w.first xs cursor) (small : xs.length ≤ 2147483647)
    (space : m.blocks.size + d.slots xs.length ≤ 2^31) (phase : Object.Ordinary k)
    (left : Eval p a m (.loc w.it.loc) m) (right : Eval p b m (.loc w.stop.loc) m)
    (key : Eval p c m (.num w.key) m) :
    ∃ out, Final w m out ∧
      To p (.live (.eval (.specialization i d.name [a,b,c]) :: k) vs m)
        (.live k (.num (xs.count w.key) :: vs) (Method.padded out (d.slots xs.length))) := by
  unfold Dict.slots at space
  obtain ⟨out,done,run⟩ := ops.traverse (vs := vs) (k := tail d k) (paid := 0) (n := 0)
    ok h (by omega) (by omega) phase
  rw [Nat.zero_add,Nat.zero_add] at run
  obtain ⟨_,last⟩ := done.ends
  refine ⟨out,done,To.step (u := .live (.eval (.call i d.name [a,b,c]) :: k) vs m) rfl rfl ?_⟩
  refine Arguments.call3_last (z := .num w.key) left right left right
    (fun _ => key _ _) ?_
  intro order stack hd
  exact (ok.launch h.toReady (by omega) hd).trans (run.trans (last.finish phase))

end Theseus.Framework.Algorithm.Count

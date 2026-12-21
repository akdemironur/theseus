import Theseus.Framework.TreeMeasure
import Theseus.Framework.Store
import Theseus.Framework.Occurrence
import TreeLibrary

/-! Verify the imported while and both arms for every finite tree
covered by the public representation. All loaded links come from
the immutable suffix of the caller's slice. -/
namespace Theseus.Tests.TreeBody
open Framework Framework.Tree Framework.Buffer TreeInput

def selected := cpp_select% (select library_declarations (.free "visit_tree")
  (some "void (int *, int) noexcept") (some "_Z10visit_treePii"))
def scan := cpp_select% (selected.position 3)
def origin : Occurrence := ⟨``selected,[3]⟩

theorem path :
    (Occurrence.Node.stmt selected.fn.body).atPath origin.path = some (.stmt scan.statement) :=
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem implementWith (metric : Measure) {p : Program} (link : Header.Linked library p) :
    Tree.Spec p selected.key := by
  intro t
  apply implement (selected.link link) (by rfl) (by rfl) (by rfl) (by decide)
    (show selected.key ≠ "main" by decide) (fun _ _ => by change 2 ≤ 5; decide)
  intro c xs len valid space
  obtain ⟨rfl,small⟩ := valid
  change c.caller.blocks.size + 5 ≤ 2^31 at space
  cpp_range_run
  cpp_range_loop (measured metric t) (0,Tree.initial t)
  · exact beginAt small
  · intro a _h
    simp only [measured,plan]
    cpp_range_run
    exact_mod_cast metric.active a.2
  · rintro ⟨seen,_|⟨⟨tree,k⟩,tasks⟩⟩ h active
    · exact absurd ((metric.active []).mpr active) (Nat.lt_irrefl _)
    simp only [measured,plan] at h active ⊢
    obtain ⟨count,depth,limit⟩ := Tree.room h
    simp only [List.length_cons] at depth ⊢
    have fit : tasks.length < capacity t := h.fits
    obtain ⟨hit,pop⟩ := Tree.remove fit ⟨tree,k⟩
    cpp_range_run
    rw [show tasks.length + 1 - 1 = tasks.length by omega,pop,
      show (↑(tasks.length+1 : Nat):Int)-1 = tasks.length by omega]
    cases tree with
    | empty =>
      cpp_range_if False
      case guard => change (0:Int) < 0 ↔ False; decide
      all_goals first | contradiction | skip
      exact ⟨(seen,tasks),h.skip.1,metric.decrease h .skip,rfl,rfl,rfl⟩
    | fork l r =>
      have row := h.head
      obtain ⟨low,high⟩ := row.bound
      unfold capacity at low
      rw [(extent t).1] at high
      have grow := h.visit.1.fits
      simp only [List.length_cons] at grow
      have more : (left l k :: tasks).length < capacity t := grow
      obtain ⟨leftHit,_⟩ := row.read (stackSize (Nat.le_of_lt fit))
      obtain ⟨_,rightHit⟩ := row.read (stackSize (Nat.le_of_lt more))
      obtain ⟨blank,putLeft⟩ := Tree.insert fit (left l k)
      obtain ⟨blank',putRight⟩ := Tree.insert more (right l r k)
      have blankSecond : ((arena t tasks).set tasks.length (left l k).link)[tasks.length+1]? =
          some 0 := by rw [putLeft]; exact blank'
      simp only [List.length_cons] at putRight
      rw [show (Tree.Task.mk (.fork l r) k).link = (k:Int) from rfl]
      cpp_range_if True
      case guard => exact iff_true_intro (by omega)
      all_goals first | contradiction | skip
      refine ⟨(seen+1,right l r k :: left l k :: tasks),h.visit.1,metric.decrease h .visit,?_,rfl,?_⟩
      · simp only [List.length_cons,Int.natCast_add,Int.natCast_one]
        rfl
      · rw [putLeft,putRight]
  rintro ⟨seen,tasks⟩ h done
  simp only [measured,plan] at h done ⊢
  obtain ⟨rfl,rfl⟩ := metric.stop h done
  obtain ⟨hit,write⟩ := Tree.finish t
  cpp_range_run
  exact ⟨⟨_,rfl⟩,rfl,write⟩

theorem implementation {p : Program} (link : Header.Linked library p) :
    Tree.Spec p selected.key := implementWith explicit link

theorem optIn {p : Program} (link : Header.Linked library p) :
    Tree.Spec p selected.key := implementWith automatic link

#print axioms implementation
#print axioms optIn
end Theseus.Tests.TreeBody

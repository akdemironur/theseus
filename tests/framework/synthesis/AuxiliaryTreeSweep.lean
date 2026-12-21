import AuxiliaryTreeStep

/-! The induction here is on a complete edge trail, independent of the
previous measure. The final count is obtained from the length of the
covered cell list. Neither null visits nor scratch reads contribute. -/
noncomputable section
namespace Theseus.Tests.TreeCells
open Framework Framework.Tree Framework.Buffer Logic Logic.Indexed TreeInput

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def writeCount := cpp_select% (Part.statement TreeBody.selected.fn.body 4)

theorem progress {t : Shape} {seen : Nat} {a : Task} {rest next : List Task}
    (h : Valid t seen (a::rest)) (edge : Edge (a::rest) next) :
    Valid t (seen + bump a) next := by
  cases edge
  · exact h.skip.1
  · exact h.visit.1

theorem Trail.sweep {p : Program} {c : Input} {t : Shape} {seen : Nat}
    {tasks : List Task} {trace : List Nat} (run : Trail tasks trace)
    (h : Valid t seen tasks) :
    Runs p c (frame c t 0 seen tasks.length) 5 (arena t tasks) [TreeBody.scan.statement]
      (fun ρ n ys => ∃ count, ρ = frame c t 0 count 0 ∧ n = 5 ∧
        ys = arena t [] ∧ 2*count = 2*seen + trace.length ∧
        Reads p c t seen tasks trace) := by
  intro store cur R k vs w Φ f resume
  apply To.wp (t := .live (loopTest active TreeCells.step .skip ++ k) vs cur)
  · exact Segment.one rfl rfl
  induction run generalizing seen store cur with
  | done =>
    apply Indexed.inspect Holds.values
    intro vals
    apply To.wp (guard c t seen [] _ _ _ f vals _ _)
    apply To.wp (To.choose (b := false) rfl)
    exact resume _ _ _ _ _ ⟨seen,rfl,rfl,rfl,rfl,.done⟩ f
  | @step a rest next tail edge _ ih =>
    have valid := progress h edge
    apply Indexed.inspect Holds.values
    intro vals
    apply To.wp (guard c t seen (a::rest) _ _ _ f vals _ _)
    apply To.wp (To.choose (b := true) rfl)
    apply (advance h edge) store cur R (.again active TreeCells.step .skip :: k) vs w Φ f
    rintro _ _ _ store' cur' ⟨rfl,rfl,rfl,hit⟩ f'
    apply To.wp (To.step (u := .live (.exec .skip :: (loopTest active TreeCells.step .skip ++ k)) vs cur')
      rfl rfl (Exec.skip _ _))
    apply ih valid store' cur' f'
    rintro _ _ _ _ _ ⟨n,rfl,rfl,rfl,visits,reads⟩ ready
    refine resume _ _ _ _ _ ⟨n,rfl,rfl,rfl,?_,.step edge hit reads⟩ ready
    rw [List.length_append,hit.length]
    omega

theorem report {p : Program} (c : Input) (t : Shape) :
    Runs p c (frame c t 0 t.count 0) 5 (arena t []) [writeCount]
      (fun ρ n ys => ρ = frame c t 0 t.count 0 ∧ n = 5 ∧ ys = result t) := by
  obtain ⟨hit,write⟩ := Tree.finish t
  cpp_range_run
  exact ⟨rfl,rfl,write⟩

/-- A certificate for the complete selected while statement. The index
list is a proof-level projection of table loads, separate from the machine
event word. Every complete trail yields the same result and coverage. -/
theorem Trail.census {p : Program} {c : Input} {t : Shape} {trace : List Nat}
    (path : Trail (Tree.initial t) trace) (small : small t) :
    Runs p c (frame c t 0 0 1) 5 (entry t) [TreeBody.scan.statement]
      (fun ρ n ys => ρ = frame c t 0 t.count 0 ∧ n = 5 ∧ ys = arena t [] ∧
        Reads p c t 0 (Tree.initial t) trace ∧ trace.length = 2*t.count ∧ trace.Nodup ∧
        ∀ i, i ∈ trace ↔ capacity t ≤ i ∧ i < (entry t).length) := by
  intro store cur R k vs w Φ f resume
  apply path.sweep (beginAt small) store cur R k vs w Φ f
  rintro _ _ _ _ _ ⟨n,rfl,rfl,rfl,visits,reads⟩ ready
  have all := path.exactly.length_eq
  rw [List.length_range'] at all
  have eq : n = t.count := by omega
  subst n
  exact resume _ _ _ _ _ ⟨rfl,rfl,rfl,reads,all,path.once⟩ ready

theorem implement {p : Program} (link : Header.Linked library p) :
    Tree.Spec p TreeBody.selected.key := by
  intro t
  apply Buffer.implement (TreeBody.selected.link link) (by rfl) (by rfl) (by rfl) (by decide)
    (show TreeBody.selected.key ≠ "main" by decide) (fun _ _ => by change 2 ≤ 5; decide)
  intro c xs len valid space
  obtain ⟨rfl,small⟩ := valid
  change c.caller.blocks.size + 5 ≤ 2^31 at space
  cpp_range_run
  intro store cur R k vs w Φ f resume
  obtain ⟨trace,path⟩ := existsTrail (beginAt small)
  apply path.census small store cur R (.exec writeCount :: k) vs w Φ f
  rintro _ _ _ store' cur' ⟨rfl,rfl,rfl,_⟩ ready
  apply report c t store' cur' R k vs w Φ ready
  rintro _ _ _ _ _ ⟨rfl,rfl,rfl⟩ done
  exact resume _ _ _ _ _ ⟨_,_,rfl,Runs.done ⟨⟨_,rfl⟩,rfl,rfl⟩⟩ done

#print axioms Trail.sweep
#print axioms Trail.census
#print axioms report
#print axioms implement
end Theseus.Tests.TreeCells
end

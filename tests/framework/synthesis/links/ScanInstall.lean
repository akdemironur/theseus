import TemplateScan
import Theseus.Applications.Seek.CursorOps
import Theseus.Applications.Seek.Borrow
import RemoveMode

/-! A linked version of tests/framework/synthesis/TemplateScan.lean.
Its point, plan, terminal analysis, shift relation and original selected
position are shared. Generalize only code execution and the cleanup
continuation from the unlinked header to the checked program. -/
noncomputable section
namespace Theseus.Tests.InferScan
open Framework Framework.VC Framework.Propagation PropagationCases
open Logic Logic.Indexed Library Library.Search WhileSearch
open Applications.Seek Applications.Seek.Operations Templates Templates.Scan
open Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {p : Program} {w : Window D} {xs : List Int} {F : Nat → Memory} {m u v z : Memory}
  {a b : View} {k : Code} {vs : Stack} {arm : Facts .scan}

theorem roomAt (ops : Operations p w locs .object m F)
    (data : Suffix w m w.first xs) (space : m.blocks.size + Mode.room .object xs.length ≤ 2^31)
    (now : (plan arm w xs m F).Live a u) : inv w m F .object a u := by
  refine ⟨now.owns,?_⟩
  have slots := (arm.read now.holds.2).slots
  have lo := now.holds.1
  have len := now.owns.1.length
  have all := data.length
  simp only [view,profile,ops.size] at slots
  simp only [Mode.room,Mode.extra] at space ⊢
  omega

theorem moveAt (ops : Operations p w locs .object m F)
    (data : Suffix w m w.first xs)
    (h : (plan arm w xs m F).Advanced a u v b z) :
    (plan arm w xs m F).valid b z ∧ (plan arm w xs m F).rank b < (plan arm w xs m F).rank a := by
  have shift : Shift w.key F a u v b z := h.change
  have lo := h.holds.1
  have len := h.owns.1.length
  have all := data.length
  have go : Propagation.allowed (profile .scan) (view w xs F a u) .back := by
    cases shift
    simp only [view,Propagation.allowed,List.length_cons] at len lo ⊢
    omega
  have eq : move (profile .scan) (view w xs F a u) = view w xs F b z := by
    cases shift
    simp only [move,view,profile,List.length_cons,Library.Method.padded_size,ops.size,
      Point.mk.injEq] at len lo ⊢
    exact ⟨trivial,by omega,by omega,by omega⟩
  have step := arm.step h.holds.2 go
  rw [eq] at step
  exact ⟨⟨by cases shift; exact Nat.le.step lo,step.1⟩,step.2⟩

def releaseAt (p : Program) (w : Window D) (m : Memory) (F : Nat → Memory)
    (a : View) (out : Memory) :=
  ∃ count, out = Method.padded (F a.1) count ∧
    ∀ k vs, To p (.live (.leave :: k) vs out)
      (.live k vs (Library.Method.padded (params w locs m) (Mode.width .object + count)))

theorem walk (proof : Facts .scan) (link : Header.Linked library p)
    (ops : Operations p w locs .object m F) (data : Suffix w m w.first xs)
    (space : m.blocks.size + Mode.room .object xs.length ≤ 2^31)
    (phase : Object.Ordinary k) :
    Traversal p WhileSearch.site.statement (F w.first) k vs
      (answer w.key (w.first,xs)) (tests w.key xs) (fun a _ => Suffix w m a.1 a.2)
      (releaseAt p w m F) := by
  have init : proof.valid (view w xs F (w.first,xs) (F w.first)) := by
    simpa [view,Propagation.start] using proof.init xs.length
  cpp_vc_while ((LoopSite.ofPosition WhileSearch.site).link link) using (plan proof w xs m F) (w.first,xs)
  cpp_vc_auto
  cpp_replay "while.initiation" => exact ⟨Nat.le_refl _,init⟩
  cpp_replay "while.footprint" => exact ⟨data,0,rfl⟩
  cpp_replay "while.room" =>
    rw [ops.size,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (tests_bound w.key xs) _) _) space
  cpp_replay "while.guard" => exact fun a u h => ops.inspect a u (roomAt ops data space h)
  cpp_replay "while.body" =>
    intro a u v h
    obtain ⟨own,room⟩ := roomAt ops data space h.toLive
    have test : Tested .object w.key a u true v := h.checked
    cases test with
    | advance i m' x ys miss =>
      obtain ⟨suffix,paid,rfl⟩ := own
      change Suffix w m i (x::ys) at suffix
      simp only [Mode.extra,List.length_cons,Library.Method.padded_size] at room
      rw [Library.Method.padded_add]
      obtain ⟨_,path⟩ := ops.increment i (paid+3) suffix.more (by
        simp only [Library.Method.padded_size,Mode.extra]
        omega)
      exact ⟨_,_,Guard.inBlock path,Shift.skip i paid x ys miss⟩
  cpp_replay "while.preservation" => exact fun _ _ _ _ _ h => (moveAt ops data h).1
  cpp_replay "while.frame" =>
    intro a u v b z h
    have step : Shift w.key F a u v b z := h.change
    cases step
    exact ⟨h.owns.1.advance,_,rfl⟩
  cpp_replay "while.progress" => exact fun _ _ _ _ _ h => (moveAt ops data h).2
  cpp_replay "while.result" =>
    intro a u v b z h
    have step : Shift w.key F a u v b z := h.change
    cases step with
    | skip _ _ _ _ miss =>
      simp only [plan,answer,seek,miss,↓reduceIte,List.drop_succ_cons,Prod.mk.injEq,and_true]
      omega
  cpp_replay "while.cost" =>
    intro a u v b z h
    have step : Shift w.key F a u v b z := h.change
    cases step with
    | skip _ _ _ _ miss =>
      simp only [plan,Library.Method.padded_size,ops.size,tests,miss,↓reduceIte]
      omega
  cpp_replay "while.exit" =>
    intro a u v h
    exact (Operations.stop a u v (roomAt ops data space h.toLive) h.checked).1.1
  cpp_replay "while.cleanup" =>
    intro a u v h
    obtain ⟨count,rfl⟩ := (Operations.stop a u v (roomAt ops data space h.toLive) h.checked).1.2
    exact ⟨count,rfl,ops.leave _ _⟩
  cpp_replay "while.finalCost" =>
    intro a u v h
    obtain ⟨_,_,_,eq,paid⟩ := terminal data h
    rw [← eq] at paid
    exact paid

def LinkedCall := ∀ {q : Program} {a : Window D} {u : Memory} {ys : List Int}
    {γ : GName} {kont : Code} {stack : Stack} (_link : Header.Linked library q)
    (_inputs : Inputs a u) (_length : a.first + ys.length = a.last)
    (_phase : Object.Ordinary kont) (_space : u.blocks.size + Mode.room .object ys.length ≤ 2^31),
    Invocation γ q (D.fn .object) [.loc a.base,.loc a.range] u (values γ a a.first ys) kont stack
      (retained u (Mode.slots .object a.key ys) (.num (result a ys)) [] (values γ a a.first ys))

/-- Objects.start also dispatches the loop instruction. Stop after its
two declarations here, because the selected Traversal owns that step. -/
theorem install (proof : Facts .scan) : LinkedCall := by
  intro q a u ys γ kont stack link input len ordinary space
  refine Invocation.observed input.data.runtime (suffix input len) ?_
  intro info order actual data gathered
  have checked := originalAt (instantiated link .int4)
  have fresh := checked.shape.locals .object
  have room : u.blocks.size + 4 ≤ 2^31 := by
    simp only [Mode.room,Mode.width,Mode.extra] at space
    omega
  let ops := Objects.dictionary checked Selection.int4.layout input fresh room
  obtain ⟨_,after,⟨count,rfl,leave⟩,cost,_,path⟩ :=
    walk (k := tail D locs .object kont) (vs := stack) proof link ops data space
      (show Object.Ordinary (tail D locs .object kont) from ordinary)
  rw [Library.Method.padded_size,ops.size,ops.size] at cost
  have slots : count = tests a.key ys := Nat.add_left_cancel cost
  subst count
  refine (launch input fresh (checked.search .object) gathered).trans ?_
  refine (Objects.first checked Selection.int4.layout fresh input room _ _).trans ?_
  refine (Objects.second checked Selection.int4.layout fresh input room _ _).trans (path.trans ?_)
  refine (return_value (ops.bound _).pad (ops.inputs after) (ops.read _ _)).trans ?_
  exact (leave _ _).trans finish_call

theorem math : LinkedCall := by infer_all .scan using install
theorem fixed : LinkedCall := install (direct .scan)
theorem noRank : LinkedCall := by omit_rank .scan using install
theorem noInvariant : LinkedCall := by omit_invariant .scan using install
theorem noFields : LinkedCall := by omit_fields .scan using install

open Remove in
theorem explicitBody : LinkedCall :=
  install (assemble .scan
    (explicitPart (capStart .scan) (capNext .scan))
    (explicitPart (fieldsStart .scan) (fieldsNext .scan))
    (manualDrop .scan))

#print axioms math
#print axioms fixed
#print axioms explicitBody
#print axioms noRank
#print axioms noInvariant
#print axioms noFields

end Theseus.Tests.InferScan

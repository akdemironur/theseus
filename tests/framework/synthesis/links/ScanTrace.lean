import ScanInstall
import ScanHistory

/-! Keep the installed guard, body, shift, paid and exit obligations.
Independently maintain the actual prefix of non-matches, newest first.
Both the change to the processed portion and the equation identifying
the returned index consume the same restoration law. -/
noncomputable section
namespace Theseus.Tests.Skipped
open Framework Framework.VC Framework.Propagation PropagationCases
open Logic Logic.Indexed Library Library.Search WhileSearch
open Applications.Seek Applications.Seek.Operations Templates Templates.Scan InferScan
open Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {p : Program} {w : Window D} {xs : List Int} {F : Nat → Memory} {m u v z : Memory}
  {a b : View} {k : Code} {vs : Stack} {arm : Facts .scan}

def recorded (proof : Facts .scan) (data : Window D) (items : List Int)
    (store : Memory) (loc : Nat → Memory) :=
  { plan proof data items store loc with
    valid := fun s heap => (plan proof data items store loc).valid s heap ∧
      Past data.key data.first items s }

theorem core (h : (recorded arm w xs m F).Live a u) :
    (plan arm w xs m F).Live a u :=
  ⟨h.holds.1,h.owns,h.room⟩

theorem seen {flag : Bool} (h : (recorded arm w xs m F).Seen a u flag v) :
    (plan arm w xs m F).Seen a u flag v :=
  ⟨core h.toLive,h.checked⟩

theorem edge (h : (recorded arm w xs m F).Advanced a u v b z) :
    (plan arm w xs m F).Advanced a u v b z :=
  ⟨seen h.toSeen,h.change⟩

theorem history (law : Restore) (h : (recorded arm w xs m F).Advanced a u v b z) :
    Past w.key w.first xs b := by
  have jump : Shift w.key F a u v b z := h.change
  cases jump with
  | skip _ _ _ _ miss => exact push law h.holds.2 miss

theorem traverse (law : Restore) (proof : Facts .scan) (link : Header.Linked library p)
    (ops : Operations p w locs .object m F) (data : Suffix w m w.first xs)
    (space : m.blocks.size + Mode.room .object xs.length ≤ 2^31)
    (phase : Object.Ordinary k) :
    Traversal p WhileSearch.site.statement (F w.first) k vs
      (answer w.key (w.first,xs)) (tests w.key xs) (fun a _ => Suffix w m a.1 a.2)
      (releaseAt p w m F) := by
  have init : proof.valid (view w xs F (w.first,xs) (F w.first)) := by
    simpa [view,Propagation.start] using proof.init xs.length
  cpp_vc_while ((LoopSite.ofPosition WhileSearch.site).link link) using (recorded proof w xs m F) (w.first,xs)
  cpp_vc_auto
  cpp_replay "while.initiation" => exact ⟨⟨Nat.le_refl _,init⟩,initial ..⟩
  cpp_replay "while.footprint" => exact ⟨data,0,rfl⟩
  cpp_replay "while.room" =>
    rw [ops.size,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (tests_bound w.key xs) _) _) space
  cpp_replay "while.guard" => exact fun a u h => ops.inspect a u (roomAt ops data space (core h))
  cpp_replay "while.body" =>
    intro a u v h
    obtain ⟨own,room⟩ := roomAt ops data space (core h.toLive)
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
  cpp_replay "while.preservation" => exact fun _ _ _ _ _ h => ⟨(moveAt ops data (edge h)).1,history law h⟩
  cpp_replay "while.frame" =>
    intro a u v b z h
    have step : Shift w.key F a u v b z := h.change
    cases step
    exact ⟨h.owns.1.advance,_,rfl⟩
  cpp_replay "while.progress" => exact fun _ _ _ _ _ h => (moveAt ops data (edge h)).2
  cpp_replay "while.result" =>
    intro a u v b z h
    exact (account law (history law h)).symm.trans (account law h.holds.2)
  cpp_replay "while.cost" =>
    intro a u v b z h
    have step : Shift w.key F a u v b z := h.change
    cases step with
    | skip _ _ _ _ miss =>
      simp only [recorded,plan,Library.Method.padded_size,ops.size,tests,miss,↓reduceIte]
      omega
  cpp_replay "while.exit" =>
    intro a u v h
    exact (Operations.stop a u v (roomAt ops data space (core h.toLive)) h.checked).1.1
  cpp_replay "while.cleanup" =>
    intro a u v h
    obtain ⟨count,rfl⟩ := (Operations.stop a u v (roomAt ops data space (core h.toLive)) h.checked).1.2
    exact ⟨count,rfl,ops.leave _ _⟩
  cpp_replay "while.finalCost" =>
    intro a u v h
    obtain ⟨_,_,_,eq,paid⟩ := terminal data (seen h)
    rw [← eq] at paid
    exact paid

theorem provide (law : Restore) (proof : Facts .scan) : LinkedCall := by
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
    traverse (k := tail D locs .object kont) (vs := stack) law proof link ops data space
      (show Object.Ordinary (tail D locs .object kont) from ordinary)
  rw [Library.Method.padded_size,ops.size,ops.size] at cost
  have slots : count = tests a.key ys := Nat.add_left_cancel cost
  subst count
  refine (launch input fresh (checked.search .object) gathered).trans ?_
  refine (Objects.first checked Selection.int4.layout fresh input room _ _).trans ?_
  refine (Objects.second checked Selection.int4.layout fresh input room _ _).trans (path.trans ?_)
  refine (return_value (ops.bound _).pad (ops.inputs after) (ops.read _ _)).trans ?_
  exact (leave _ _).trans finish_call

end Theseus.Tests.Skipped

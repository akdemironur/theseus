import TemplateFacts

/-! Parameterize the physical obligations of PropagationScan by the numeric
    relation and its checked interface. Both routes use the same local effects. -/
namespace Theseus.Tests.Templates.Scan
open Framework Framework.VC Framework.Propagation PropagationCases
open Logic Logic.Indexed Library Library.Search WhileSearch
open Applications.Seek Applications.Seek.Operations

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def view (w : Window D) (xs : List Int) (F : Nat → Memory) (a : View) (u : Memory) : Point :=
  ⟨xs.length,a.1-w.first,xs.length-a.2.length,u.blocks.size-(F w.first).blocks.size⟩

def plan (arm : Facts .scan) (w : Window D) (xs : List Int) (m : Memory)
    (F : Nat → Memory) : Plan View View where
  valid a u := w.first ≤ a.1 ∧
    arm.valid (view w xs F a u)
  footprint := live w m F
  rank a := xs.length-(a.1-w.first)
  slots a := tests w.key a.2
  value := answer w.key
  tested := Tested .object w.key
  move := Shift w.key F

variable {w : Window D} {xs : List Int} {F : Nat → Memory} {m u v z : Memory}
  {a b : View} {k : Code} {vs : Stack} {arm : Facts .scan}

theorem ready (ops : Operations library w locs .object m F)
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

theorem advance (ops : Operations library w locs .object m F)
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

theorem terminal (data : Suffix w m w.first xs)
    (h : (plan arm w xs m F).Seen a u false v) :
    ∃ edge, Propagation.allowed (profile .scan) (view w xs F a u) edge ∧
      (edge = .exhausted ∧ rank (view w xs F a u) = 0 ∨
       edge = .found ∧ 0 < rank (view w xs F a u)) ∧
      tests w.key a.2 = charge (profile .scan) edge ∧
      v.blocks.size = u.blocks.size + charge (profile .scan) edge := by
  have len := h.owns.1.length
  have all := data.length
  have t : Tested .object w.key a u false v := h.checked
  have lo := h.holds.1
  cases t with
  | empty i m' =>
    have endAt : Propagation.allowed (profile .scan) (view w xs F (i,[]) u) .exhausted := by
      simp only [view,Propagation.allowed,List.length_nil] at len ⊢
      omega
    exact ⟨_,endAt,.inl ⟨rfl,Nat.sub_eq_zero_of_le (arm.stop h.holds.2 endAt).1⟩,rfl,Library.Method.padded_size ..⟩
  | found i m' ys =>
    have hit : Propagation.allowed (profile .scan) (view w xs F (i,w.key::ys) u) .found := by
      refine ⟨rfl,?_⟩
      simp only [view,List.length_cons] at lo len ⊢
      omega
    exact ⟨_,hit,.inr ⟨rfl,Nat.sub_pos_of_lt hit.2⟩,by simp [tests,charge],Library.Method.padded_size ..⟩

def Goal : Prop := ∀ {w : Window D} {xs : List Int} {F : Nat → Memory} {m : Memory} {k : Code} {vs : Stack}
    (_ops : Operations library w locs .object m F)
    (_data : Suffix w m w.first xs)
    (_space : m.blocks.size + Mode.room .object xs.length ≤ 2^31)
    (_phase : Object.Ordinary k),
    Traversal library site.statement (F w.first) k vs
      (answer w.key (w.first,xs)) (tests w.key xs) (fun a _ => Suffix w m a.1 a.2)
      (release w m F)

theorem scan (arm : Facts .scan) : Goal := by
  intro w xs F m k vs ops data space phase
  have init : arm.valid (view w xs F (w.first,xs) (F w.first)) := by
    simpa [view,Propagation.start] using arm.init xs.length
  cpp_vc_while WhileSearch.site using (plan arm w xs m F) (w.first,xs)
  cpp_vc_auto
  cpp_replay "while.initiation" => exact ⟨Nat.le_refl _,init⟩
  cpp_replay "while.footprint" => exact ⟨data,0,rfl⟩
  cpp_replay "while.room" =>
    rw [ops.size,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (tests_bound w.key xs) _) _) space
  cpp_replay "while.guard" => exact fun a u h => ops.inspect a u (ready ops data space h)
  cpp_replay "while.body" =>
    intro a u v h
    obtain ⟨own,room⟩ := ready ops data space h.toLive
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
  cpp_replay "while.preservation" => exact fun _ _ _ _ _ h => (advance ops data h).1
  cpp_replay "while.frame" =>
    intro a u v b z h
    have step : Shift w.key F a u v b z := h.change
    cases step
    exact ⟨h.owns.1.advance,_,rfl⟩
  cpp_replay "while.progress" => exact fun _ _ _ _ _ h => (advance ops data h).2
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
    exact (Operations.stop a u v (ready ops data space h.toLive) h.checked).1.1
  cpp_replay "while.cleanup" =>
    intro a u v h
    obtain ⟨count,rfl⟩ := (Operations.stop a u v (ready ops data space h.toLive) h.checked).1.2
    exact ⟨count,rfl,ops.leave _ _⟩
  cpp_replay "while.finalCost" =>
    intro a u v h
    obtain ⟨_,_,_,eq,paid⟩ := terminal data h
    rw [← eq] at paid
    exact paid

theorem template : Goal := scan (direct _)
theorem automatic (mode : Propagation.Method) : Goal := scan (inferred _ mode)

#print axioms template
#print axioms automatic
end Theseus.Tests.Templates.Scan

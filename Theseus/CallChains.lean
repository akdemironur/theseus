import Theseus.Control
import Theseus.Shuffles

namespace Theseus

/-- N4861 [conv.lval]/3, [dcl.init.ref]/5 and [conv.integral]. A load
    captures a value at a specific point. A qualification conversion can
    preserve the location. Neither creates a temporary or a scope. -/
def chainCast (i : Info) (kind : String) : Bool :=
  match i.ty with
  | .uchar | .int | .uint | .long | .ulong | .bool | .ptr _ =>
    ["NoOp", "LValueToRValue", "IntegralCast", "IntegralToBoolean", "PointerToBoolean"].contains kind
  | _ => false

/-- Split only chains originating in a direct free call. In particular
    a load from a plain variable is not itself a nested call. -/
def argumentCall (p : Program) : Expr → Bool
  | .call _ f _ | .specialization _ f _ => !isMethod p f
  | .cast i kind child => chainCast i kind && argumentCall p child
  | _ => false

/-- [intro.execution]/10–11 and [expr.call]/8. Each argument and all its
    conversions must finish before the caller can run. Receiver evaluation,
    temporary materialization and multi-argument calls stay together. -/
def callChain (p : Program) (slot : Nat) : Expr → List CallStage → List CallStage
  | e@(.call i f [child]), tail | e@(.specialization i f [child]), tail =>
    if !isMethod p f && argumentCall p child then
      callChain p slot child (.parent slot i (.invoke f) :: tail)
    else .start slot e :: tail
  | e@(.cast i kind child), tail =>
    if chainCast i kind && argumentCall p child then
      callChain p slot child (.parent slot i (.convert kind) :: tail)
    else .start slot e :: tail
  | e, tail => .start slot e :: tail

def callChains (p : Program) (tree : CallTree) : List (List CallStage) :=
  tree.leaves.zipIdx.map fun (e, slot) => callChain p slot e []

/-- Avoid duplicating the ordinary leaf permutations on flat trees. -/
def nestedChains (p : Program) (tree : CallTree) : Option (List (List CallStage)) :=
  let chains := callChains p tree
  if chains.any (fun xs => xs.length > 1) then some chains else none

def CallStage.slot : CallStage → Nat
  | .start n _ | .parent n _ _ => n

/-- Each chain has one initial evaluation. Every later stage consumes
    the result from that chain's own slot. -/
theorem callChain_shape (p : Program) (slot : Nat) (e : Expr) (tail : List CallStage) :
    ∃ first parents, callChain p slot e tail = .start slot first :: (parents ++ tail) ∧
      ∀ s ∈ parents, ∃ i f, s = CallStage.parent slot i f := by
  fun_induction callChain p slot e tail
  all_goals try exact ⟨_, [], rfl, by simp⟩
  all_goals
    rename_i i f child rest eligible ih
    obtain ⟨first, ps, eq, parent⟩ := ih
    first
    | refine ⟨first, ps ++ [.parent slot i (.invoke f)], ?_, ?_⟩; · simpa using eq
    | refine ⟨first, ps ++ [.parent slot i (.convert f)], ?_, ?_⟩; · simpa using eq
    · intro s hs
      rcases List.mem_append.mp hs with hp | he
      · exact parent s hp
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨_, _, rfl⟩

theorem stage_slot (member : stage ∈ callChain p slot e []) : stage.slot = slot := by
  obtain ⟨first, parents, eq, shape⟩ := callChain_shape p slot e []
  rw [eq, List.append_nil] at member
  rcases List.mem_cons.mp member with rfl | h
  · rfl
  · obtain ⟨i, f, rfl⟩ := shape _ h
    rfl

/-- Project any legal schedule to an original leaf. Occurrence indices
    distinguish even syntactically identical calls. Every stage of that
    leaf occurs exactly in its original child-before-parent order. -/
theorem chain_projection (order : Shuffled (callChains p tree) schedule)
    (leaf : (e, n) ∈ tree.leaves.zipIdx) :
    schedule.filter (fun s => s.slot == n) = callChain p n e [] := by
  obtain ⟨pre, post, eq⟩ := List.append_of_mem leaf
  have unique : (tree.leaves.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _ (by decide)
  rw [eq, List.map_append, List.map_cons, List.nodup_append] at unique
  have absent : n ∉ (pre ++ post).map Prod.snd := by
    rw [List.map_append]
    intro h
    rcases List.mem_append.mp h with left | right
    · exact unique.2.2 n left n (.head _) rfl
    · exact (List.nodup_cons.mp unique.2.1).1 right
  unfold callChains at order
  rw [eq, List.map_append, List.map_cons] at order
  apply order.project
  · exact List.filter_eq_self.mpr fun _ h => beq_iff_eq.mpr (stage_slot h)
  · rw [← List.map_append]
    apply List.filter_eq_nil_iff.mpr
    intro stage mem he
    obtain ⟨_, chain, entry⟩ := List.mem_flatten.mp mem
    obtain ⟨⟨x, j⟩, member, rfl⟩ := List.mem_map.mp chain
    exact absent (List.mem_map.mpr ⟨(x, j), member, (stage_slot entry).symm.trans (beq_iff_eq.mp he)⟩)

/-- An eligible argument conversion appears exactly at the end of its
    child's chain and before invocation. Other slots may run on either
    side of the conversion. -/
theorem conversion_projection (order : Shuffled (callChains p tree) schedule)
    (leaf : (Expr.call i f [.cast j kind child], n) ∈ tree.leaves.zipIdx)
    (free : isMethod p f = false) (cast : chainCast j kind = true)
    (source : argumentCall p child = true) :
    schedule.filter (fun s => s.slot == n) =
      callChain p n child [.parent n j (.convert kind), .parent n i (.invoke f)] := by
  rw [chain_projection order leaf]
  simp [callChain, argumentCall, free, cast, source]

/-- In particular, a parent can never be the first stage in its slot. -/
theorem parent_after_child
    (order : Shuffled (callChains p tree) (done ++ .parent n i f :: todo)) :
    ∃ x, CallStage.start n x ∈ done := by
  have mem := order.perm.mem_iff.mp (List.mem_append.mpr (.inr (List.mem_cons_self ..)))
  obtain ⟨_, chain, entry⟩ := List.mem_flatten.mp mem
  obtain ⟨⟨x, j⟩, leaf, rfl⟩ := List.mem_map.mp chain
  have eq : n = j := stage_slot entry
  subst j
  obtain ⟨first, parents, shape, _⟩ := callChain_shape p n x []
  have projected := chain_projection order leaf
  rw [List.filter_append, List.filter_cons, shape] at projected
  have self : (CallStage.slot (.parent n i f) == n) = true := by simp [CallStage.slot]
  rw [ite_eq_left self] at projected
  cases hd : done.filter (fun s => s.slot == n) with
  | nil => simp [hd] at projected
  | cons a as =>
    rw [hd, List.cons_append] at projected
    cases (List.cons.inj projected).1
    have hit : .start n first ∈ done.filter (fun s => s.slot == n) := by
      rw [hd]
      exact .head _
    exact ⟨first, (List.mem_filter.mp hit).1⟩

/-- One result is pushed for each successfully completed stage, newest
    first. An earlier result in a slot is hidden by the next one. -/
def Recorded (done : List CallStage) (saved : CallResults) : Prop :=
  saved.map Prod.fst = (done.map CallStage.slot).reverse

theorem Recorded.push (h : Recorded done saved) (s : CallStage) (v : Value) :
    Recorded (done ++ [s]) ((s.slot, v) :: saved) := by
  unfold Recorded at *
  simp [h]

private theorem Recorded.has (h : Recorded done saved) (entry : CallStage.start n x ∈ done) :
    ∃ v, saved.lookup n = some v := by
  have key : n ∈ saved.map Prod.fst := by
    rw [h, List.mem_reverse]
    exact List.mem_map.mpr ⟨_, entry, rfl⟩
  obtain ⟨pair, member, eq⟩ := List.mem_map.mp key
  cases found : saved.lookup n with
  | some v => exact ⟨v, rfl⟩
  | none =>
    have ne := List.lookup_eq_none_iff.mp found pair member
    simp [eq] at ne

theorem parent_ready (order : Shuffled (callChains p tree) (done ++ .parent n i f :: todo))
    (h : Recorded done saved) : ∃ v, saved.lookup n = some v := by
  obtain ⟨_, entry⟩ := parent_after_child order
  exact h.has entry

/-- If every scheduled stage returns a value, replay has exactly one
    current result for each original leaf. -/
theorem replay_ready (order : Shuffled (callChains p tree) done) (h : Recorded done saved) :
    ∃ vals, (List.range tree.leaves.length).mapM (fun n => saved.lookup n) = some vals ∧
      vals.length = tree.leaves.length := by
  have all : ∀ n ∈ List.range tree.leaves.length, ∃ v, saved.lookup n = some v := by
    intro n member
    rw [List.range_eq_range', ← List.zipIdx_map_snd 0 tree.leaves] at member
    obtain ⟨⟨x, j⟩, leaf, rfl⟩ := List.mem_map.mp member
    have projected := chain_projection order leaf
    obtain ⟨first, _, shape, _⟩ := callChain_shape p j x []
    rw [shape] at projected
    have hit : .start j first ∈ done.filter (fun s => s.slot == j) := by
      rw [projected]
      exact .head _
    exact h.has (List.mem_filter.mp hit).1
  suffices ∀ ns : List Nat, (∀ n ∈ ns, ∃ v, saved.lookup n = some v) →
      ∃ vals, ns.mapM (fun n => saved.lookup n) = some vals ∧ vals.length = ns.length by
    simpa using this _ all
  intro ns
  induction ns with
  | nil => exact fun _ => ⟨[], rfl, rfl⟩
  | cons n ns ih =>
    intro found
    obtain ⟨v, hv⟩ := found n (.head _)
    obtain ⟨vs, hvs, len⟩ := ih fun k hk => found k (.tail _ hk)
    exact ⟨v :: vs, by simp [hv, hvs], by simp [len]⟩

/-- The newest value of a slot shadows only its own child. There is no
    reevaluation of the child, nor an extra scope between invocations. -/
inductive CallPlan (tree : CallTree) (saved : CallResults) (k : Code) (vs : Stack) (m : Memory) :
    List CallStage → State → Prop where
  | start : CallPlan tree saved k vs m (.start slot e :: todo)
      (.live (.eval e :: .saveCall tree slot todo saved :: k) vs m)
  | parent : saved.lookup slot = some v →
      CallPlan tree saved k vs m (.parent slot i (.invoke f) :: todo)
        (.live (.invoke i f [0] :: .saveCall tree slot todo saved :: k) (v :: vs) m)
  | convert : saved.lookup slot = some v →
      CallPlan tree saved k vs m (.parent slot i (.convert kind) :: todo)
        (.live (.cast i kind :: .saveCall tree slot todo saved :: k) (v :: vs) m)
  | replay : (List.range tree.leaves.length).mapM (fun slot => saved.lookup slot) = some vals →
      CallPlan tree saved k vs m [] (.live (tree.replay vals ++ k) vs m)
  | missing : saved.lookup slot = none →
      CallPlan tree saved k vs m (.parent slot i f :: todo) (invalid "missing argument result")
  | incomplete : (List.range tree.leaves.length).mapM (fun slot => saved.lookup slot) = none →
      CallPlan tree saved k vs m [] (invalid "missing call tree result")

def nextStage (tree : CallTree) (saved : CallResults) (k : Code) (vs : Stack) (m : Memory) :
    List CallStage → State
  | [] =>
    match (List.range tree.leaves.length).mapM (fun slot => saved.lookup slot) with
    | some vals => .live (tree.replay vals ++ k) vs m
    | none => invalid "missing call tree result"
  | .start slot e :: todo => .live (.eval e :: .saveCall tree slot todo saved :: k) vs m
  | .parent slot i f :: todo =>
    match saved.lookup slot with
    | some v =>
      let cmd := match f with
        | .invoke fn => Instr.invoke i fn [0]
        | .convert kind => .cast i kind
      .live (cmd :: .saveCall tree slot todo saved :: k) (v :: vs) m
    | none => invalid "missing argument result"

theorem callPlan_iff :
    CallPlan tree saved k vs m todo s ↔ nextStage tree saved k vs m todo = s := by
  constructor
  · intro h
    cases h with
    | start => rfl
    | parent h | convert h | replay h | missing h | incomplete h => simp [nextStage, h]
  · rintro rfl
    rcases todo with _ | ⟨(⟨slot, e⟩ | ⟨slot, i, f⟩), todo⟩
    · cases h : (List.range tree.leaves.length).mapM (fun slot => saved.lookup slot) <;>
        simp only [nextStage, h]
      · exact .incomplete h
      · exact .replay h
    · exact .start
    · cases h : saved.lookup slot <;> simp only [nextStage, h]
      · exact .missing h
      · cases f
        · exact .parent h
        · exact .convert h

inductive SaveCall (tree : CallTree) (slot : Nat) (todo : List CallStage)
    (saved : CallResults) (k : Code) (m : Memory) : Stack → State → Prop where
  | empty : SaveCall tree slot todo saved k m [] (invalid "missing call result")
  | result : CallPlan tree ((slot, v) :: saved) k vs m todo out →
      SaveCall tree slot todo saved k m (v :: vs) out

def saveCall (tree : CallTree) (slot : Nat) (todo : List CallStage)
    (saved : CallResults) (k : Code) (m : Memory) : Stack → State
  | [] => invalid "missing call result"
  | v :: vs => nextStage tree ((slot, v) :: saved) k vs m todo

theorem saveCall_iff :
    SaveCall tree slot todo saved k m vs out ↔ saveCall tree slot todo saved k m vs = out := by
  constructor
  · intro h
    cases h with
    | empty => rfl
    | result h => exact callPlan_iff.mp h
  · rintro rfl
    cases vs with
    | nil => exact .empty
    | cons => exact .result (callPlan_iff.mpr rfl)

end Theseus

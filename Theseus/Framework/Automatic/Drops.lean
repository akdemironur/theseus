import Theseus.Framework.Automatic.Sequence

/-! Restore the enclosing scope, including frames and possible live
exceptions outside the lexical inventory. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {T : Table α} {p : Program} {m mid out : Memory} {rest : List Scope}
  {xs ys zs : List α} {n j : Nat} {a b : α} {γ : GName} {k : Code} {vs : Stack}

namespace Table

theorem actionsOf (live : ∀ a ∈ xs, T.valid m a) (scope : m.scopes = T.scope xs :: rest) :
    m.actions = Memory.interleaveExits (T.scope xs).owned (T.scope xs).exits := by
  let active := fun id : Nat => m.blocks[id]?.join.any fun b =>
    b.phase != .ended || b.owedAt.isSome
  have valid : ∀ a ∈ xs, active (T.root a) = true := by
    intro a ha
    obtain ⟨b,live,phase⟩ := T.active (live _ ha)
    simp [active,live,phase]
    exact Or.inl rfl
  have roots : (T.scope xs).owned.filter active = (T.scope xs).owned := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact valid _ ha
  have dtors : (T.scope xs).exits.filter (fun item =>
      match item.2 with | .loc addr => active addr.block | _ => false) = (T.scope xs).exits := by
    apply List.filter_eq_self.mpr
    intro item mem
    obtain ⟨a,ha,q⟩ := List.mem_filterMap.mp mem
    unfold pending at q
    obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp q
    exact valid _ ha
  simp only [Memory.actions,scope]
  change Memory.interleaveExits ((T.scope xs).owned.filter active) _ = _
  rw [roots]
  exact congrArg (Memory.interleaveExits (T.scope xs).owned) dtors

theorem actions (live : ∀ a ∈ xs, T.valid m a) (scope : m.scopes = T.scope xs :: rest)
    (order : T.ordered xs) : m.actions = xs.map T.entry :=
  (actionsOf live scope).trans order

theorem exit (live : ∀ a ∈ xs, T.valid m a) (scope : m.scopes = T.scope xs :: rest)
    (order : T.ordered xs) :
    To p (.live (.leave :: k) vs m) (.live (T.code xs ++ .expire :: k) vs m) := by
  refine Segment.one ?_ rfl
  change [State.live (cleanupCode m ++ k) vs m] = _
  simp [cleanupCode,actions live scope order,code,Function.comp_def]

theorem leaveGone {sc : Scope} (scope : m.scopes = sc :: rest)
    (gone : ∀ i ∈ sc.owned, ∀ b, m.blocks[i]? ≠ some (some b)) :
    m.leave = {m with scopes := rest} := by
  simp only [Memory.leave,scope]
  generalize sc.owned = ids at gone ⊢
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have tail := ih (fun _ h => gone _ (.tail _ h))
    rw [List.foldl_cons]
    have inactive : ({m with scopes := rest} : Memory).expire i = {m with scopes := rest} := by
      cases hi : m.blocks[i]? with
      | none => cases n : m.blocks.size <;> simp [Memory.expire,n,Memory.retire,hi]
      | some b =>
        cases b with
        | none => cases n : m.blocks.size <;> simp [Memory.expire,n,Memory.retire,hi]
        | some b => exact (gone i (.head _) b hi).elim
    cases h : m.blocks[i]? with
    | none => simpa only [h,inactive] using tail
    | some b =>
      cases b with
      | none => simpa only [h,inactive] using tail
      | some b => exact (gone _ (.head _) b h).elim

theorem Cleared.leave (done : T.Cleared xs m out) (scope : m.scopes = T.scope xs :: rest) :
    out.leave = {out with scopes := rest} := by
  apply leaveGone (done.scopes.trans scope)
  intro i hi b alive
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  exact (done.only _ _ alive).2 ⟨a,ha,T.contains a⟩

theorem Destructor.cleanup (spec : T.Destructor p) :
    Cleanup T.book p xs (T.charge xs) := by
  intro m rest γ k vs live scope rt room
  change ∀ a ∈ xs, T.valid m a at live
  change m.scopes = T.scope xs :: rest at scope
  have separate : heap γ m ∗ T.packed γ xs ⊢ ⌜T.separate xs ∧ T.ordered xs⌝ := by
    iintro ⟨-,H⟩
    ihave ⟨S,-⟩ := unpack $$ H
    iexact S
  apply Rule.inspect separate
  rintro ⟨apart,order⟩
  refine Rule.consequence (P := T.bundle γ xs) ?_ ?_ (fun _ _ _ => .rfl)
  · intro h Q R next
    apply To.wp (exit live scope order)
    refine spec.all live apart room h Q R ?_
    intro e mid w
    iintro ⟨W,%facts,F⟩
    obtain ⟨rfl,done⟩ := facts
    have finish : To p (.live (.expire :: k) vs mid) (.live k vs {mid with scopes := rest}) := by
      rw [← done.leave scope]
      exact Segment.one rfl rfl
    have shift : heap γ mid ⊢ heap γ {mid with scopes := rest} := heap.transport (fun _ _ h => h) rt
    ihave W := shift $$ W
    simp only [resume]
    iapply finish.wp (next .fall {mid with scopes := rest} w)
    iframe W F
    ipureintro
    exact ⟨rfl,rfl,done.size,done.keep,done.only⟩
  · iintro H
    ihave ⟨-,B⟩ := unpack $$ H
    iexact B

end Table

end Theseus.Framework.Automatic

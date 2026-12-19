import Theseus.Library.Unique.Cleanup

/-! Connect the abstract stack to the machine's lexical cleanup list.
The same rule works with a pending return and a pending propagation. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

def lexical (xs : List Item) : Scope :=
  {names := xs.map (fun a => (a.site.id,a.site.loc))
   owned := xs.map (fun a => a.site.root)
   exits := xs.map (fun a => (dtorName,.loc a.site.loc))}

variable {m out : Memory} {V : View} {xs : List Item} {rest : List Scope}
  {p : Program} {k : Code} {vs : Stack} {γ : Iris.GName} {f : Fresh}

theorem Fresh.lexical (f : Fresh) (sc : f.sc = Unique.lexical xs)
    (before : ∀ a ∈ xs, a.site.root < f.bs.size) (m : Memory) (h : Holding) :
    f.scheduled = Unique.lexical (⟨f.site m,h⟩ :: xs) := by
  have keep : (Unique.lexical xs).exits.filter (·.2 != .loc f.loc) =
      (Unique.lexical xs).exits := by
    apply List.filter_eq_self.mpr
    intro x mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    change (!(a.site.root == f.bs.size && (0 : Nat) == 0)) = true
    simp [Nat.ne_of_lt (before a ha)]
  simp only [scheduled,Memory.schedule,named,sc,keep,show f.loc.block = f.bs.size from rfl,List.erase_cons_head]
  rfl

private theorem action_list (xs : List Item) :
    Memory.interleaveExits (lexical xs).owned (lexical xs).exits = (lexical xs).exits := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have eq : (Value.loc a.site.loc == Value.loc ⟨a.site.root,0⟩) = true := by
      change (a.site.root == a.site.root && (0 : Nat) == 0) = true
      simp
    simp only [lexical,List.map_cons,Memory.interleaveExits,eq,↓reduceIte]
    exact congrArg (List.cons _) ih

theorem View.actions (live : V.liveItems m xs) (sc : m.scopes = lexical xs :: rest) :
    m.actions = (lexical xs).exits := by
  let active := fun id : Nat => m.blocks[id]?.join.any fun b =>
      b.phase != .ended || b.owedAt.isSome
  have ok : ∀ a ∈ xs, active a.site.root = true := by
    intro a ha
    obtain ⟨b,hb,phase⟩ := V.active (live _ ha).1
    simp [active,hb,phase]
    exact Or.inl rfl
  have first : (lexical xs).owned.filter active = (lexical xs).owned := by
    apply List.filter_eq_self.mpr
    intro i mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact ok a ha
  have second : (lexical xs).exits.filter (fun pair =>
      match pair.2 with | .loc a => active a.block | _ => false) = (lexical xs).exits := by
    apply List.filter_eq_self.mpr
    intro i mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact ok a ha
  simp only [Memory.actions,sc]
  change Memory.interleaveExits ((lexical xs).owned.filter active) _ = _
  rw [first]
  exact (congrArg (Memory.interleaveExits (lexical xs).owned) second).trans (action_list xs)

theorem View.leave (live : V.liveItems m xs) (sc : m.scopes = lexical xs :: rest) :
    To p (.live (.leave :: k) vs m) (.live (teardown xs ++ .expire :: k) vs m) := by
  refine Segment.one ?_ rfl
  change [State.live (cleanupCode m ++ k) vs m] = _
  simp [cleanupCode,View.actions live sc,lexical,teardown,Function.comp_def]

private theorem skipExpired (ids : List Nat) (out : Memory)
    (gone : ∀ i ∈ ids, out.blocks[i]? = some none) :
    ids.foldl (fun (mem : Memory) (id : Nat) =>
      match mem.blocks[id]? with
      | some (some {storage := .member, ..}) => mem
      | _ => mem.expire id) out = out := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have dead := gone _ (.head _)
    have eq : out.expire i = out := by
      have same : Memory.retire out.blocks.size out.blocks i = out.blocks := by
        cases out.blocks.size <;> simp [Memory.retire,dead]
      simp [Memory.expire,same]
    simp only [List.foldl_cons,dead,eq]
    exact ih (fun _ h => gone _ (.tail _ h))

theorem Cleared.leave (cleared : Cleared xs m out) (sc : m.scopes = lexical xs :: rest) :
    out.leave = {out with scopes := rest} := by
  simp only [Memory.leave,cleared.scopes,sc]
  apply skipExpired
  intro j mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  exact cleared.expired _ ⟨a,ha,.inl (.inl rfl)⟩


open Iris Iris.BI
local bi (IProp CppGF)

/-- Relate the verified destructor sequence to the real lexical exit.
The caller chooses the suffix, which may propagate an exception. -/
theorem Destroy.leave (spec : Destroy p V) (live : V.liveItems m xs)
    (sc : m.scopes = lexical xs :: rest) (runtime : (Memory.mk m.blocks rest).constantFloor = none)
    (room : m.blocks.size + xs.length ≤ 2^31) :
    Rule γ p (.live (.leave :: k) vs m) m (V.items γ xs) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = entries xs ∧
        ∃ mid, Cleared xs m mid ∧ out = {mid with scopes := rest}⌝)) := by
  intro hist post frame next
  apply To.wp (View.leave live sc)
  refine spec.all live room hist post frame ?_
  intro e mid ev
  iintro ⟨W,%facts,F⟩
  obtain ⟨rfl,rfl,cleared⟩ := facts
  simp only [resume]
  have path : To p (.live (.expire :: k) vs mid) (.live k vs {mid with scopes := rest}) := by
    rw [← cleared.leave sc]
    exact Segment.one rfl rfl
  have change : heap γ mid ⊢ heap γ {mid with scopes := rest} :=
    heap.transport (fun _ _ h => h) runtime
  ihave W := change $$ W
  have finish := next .fall {mid with scopes := rest} (entries xs)
  dsimp only [resume] at finish
  iapply path.wp finish
  iframe W F
  ipureintro
  exact ⟨rfl,rfl,mid,cleared,rfl⟩

end Theseus.Library.Unique

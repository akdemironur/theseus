import Theseus.Framework.Automatic.Scalar

/-! Memory.interleaveExits ends at the oldest scheduled destructor.
Any older scalar locals retire in the final expire instruction. The
following laws keep their resources through every explicit action,
then account for the whole trailing group at that single transition. -/
noncomputable section
namespace Theseus.Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {T : Table α} {m mid out : Memory} {rest : List Scope}
  {p : Program} {k : Code} {vs : Stack} {γ : GName}

namespace Table

variable {xs ys : List α}

theorem charge_append (T : Table α) (xs ys : List α) :
    T.charge (xs ++ ys) = T.charge xs + T.charge ys := by
  induction xs with
  | nil => simp [charge]
  | cons _ _ ih => simp only [List.cons_append,charge,ih,Nat.add_assoc]

theorem Cleared.append (left : T.Cleared xs m mid) (right : T.Cleared ys mid out) :
    T.Cleared (xs ++ ys) m out := by
  refine ⟨right.scopes.trans left.scopes,?_,?_,?_⟩
  · rw [right.size,left.size,charge_append,Nat.add_assoc]
  · intro j lt other
    obtain ⟨old,fresh⟩ := not_or.mp (mt Ledger.owns_append.mpr other)
    exact (right.keep _ (by rw [left.size]; omega) fresh).trans (left.keep _ lt old)
  intro j b live
  obtain ⟨before,fresh⟩ := right.only j b live
  obtain ⟨prior,old⟩ := left.only j b before
  exact ⟨prior,mt Ledger.owns_append.mp (not_or.mpr ⟨old,fresh⟩)⟩

theorem exitPrefix (live : ∀ a ∈ xs, T.valid m a) (scope : m.scopes = T.scope xs :: rest)
    (order : Memory.interleaveExits (T.scope xs).owned (T.scope xs).exits = ys.map T.entry) :
    To p (.live (.leave :: k) vs m) (.live (T.code ys ++ .expire :: k) vs m) := by
  refine Segment.one ?_ rfl
  change [State.live (cleanupCode m ++ k) vs m] = _
  simp [cleanupCode,(actionsOf live scope).trans order,code,Function.comp_def]

end Table

namespace Scalar

variable {ys : List (α ⊕ Item)} {zs : List Item} {a : Item}

def drain (m : Memory) : List Item → Memory
  | [] => m
  | a::xs => drain (Library.Dynamic.released m a.root) xs

private def retireLocal (m : Memory) (j : Nat) :=
  match m.blocks[j]? with
  | some (some {storage := .member, ..}) => m
  | _ => m.expire j

private theorem retireLive (valid : Valid m a) (rest : List Scope) :
    retireLocal {m with scopes := rest} a.root =
      {(Library.Dynamic.released m a.root) with scopes := rest} := by
  obtain ⟨b,live,⟨auto,whole,elements,pending,fields⟩,_⟩ := valid.live
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  have retire : Memory.retire m.blocks.size m.blocks a.root = m.blocks.setIfInBounds a.root none := by
    cases size : m.blocks.size with
    | zero => omega
    | succ _ => simp [Memory.retire,live,whole,elements,pending,fields]
  cases b
  cases auto
  simp [retireLocal,live,Memory.expire,retire,Library.Dynamic.released]

private theorem drainFacts (live : ∀ a ∈ zs.map Sum.inr, (T.sum table).valid m a)
    (apart : (T.sum table).separate (zs.map Sum.inr)) (rest : List Scope) :
    (T.sum table).Cleared (zs.map Sum.inr) m (drain m zs) ∧
    (zs.map Item.root).foldl retireLocal {m with scopes := rest} =
      {(drain m zs) with scopes := rest} := by
  induction zs generalizing m with
  | nil =>
    exact ⟨⟨rfl,rfl,fun _ _ _ => rfl,fun _ _ h => ⟨h,by simp [Ledger.owns]⟩⟩,rfl⟩
  | cons a zs ih =>
    rw [List.map_cons] at live apart
    obtain ⟨different,sep⟩ := List.pairwise_cons.mp apart
    have head : Valid m a := live _ (.head _)
    have step := (Table.Inclusion.inr T table).step (released head)
    have keep := Table.remaining (fun b w => live b (.tail _ w)) different step
    obtain ⟨done,eq⟩ := ih keep sep
    refine ⟨done.cons step,?_⟩
    rw [List.map_cons,List.foldl_cons,retireLive head,drain]
    exact eq

private theorem drainHeap (live : ∀ a ∈ zs.map Sum.inr, (T.sum table).valid m a)
    (apart : (T.sum table).separate (zs.map Sum.inr)) :
    heap γ m ∗ (T.sum table).bundle γ (zs.map Sum.inr) ⊢ |==> heap γ (drain m zs) := by
  induction zs generalizing m with
  | nil =>
    rw [drain]
    iintro ⟨W,-⟩
    imodintro
    iexact W
  | cons a zs ih =>
    rw [List.map_cons] at live apart ⊢
    obtain ⟨different,sep⟩ := List.pairwise_cons.mp apart
    have head : Valid m a := live _ (.head _)
    have step := (Table.Inclusion.inr T table).step (released head)
    have keep := Table.remaining (fun b w => live b (.tail _ w)) different step
    rw [Table.bundle,drain,show (T.sum table).resource γ (.inr a) = resource γ a from rfl]
    iintro ⟨W,A,Tail⟩
    imod revoke head $$ [$W $A] with W
    iapply ih keep sep $$ [$W $Tail]

private theorem leaveTail (done : (T.sum table).Cleared ys m mid)
    (scope : m.scopes = (T.sum table).scope (ys ++ zs.map Sum.inr) :: rest)
    (eq : (zs.map Item.root).foldl retireLocal {mid with scopes := rest} =
      {(drain mid zs) with scopes := rest}) :
    mid.leave = {(drain mid zs) with scopes := rest} := by
  let sc := (T.sum table).scope ys
  have gone : ∀ i ∈ sc.owned, ∀ b, mid.blocks[i]? ≠ some (some b) := by
    intro i hi b live
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact (done.only _ _ live).2 ⟨a,ha,(T.sum table).contains a⟩
  have skip : sc.owned.foldl retireLocal {mid with scopes := rest} = {mid with scopes := rest} :=
    Table.leaveGone (m := {mid with scopes := sc :: rest}) (sc := sc) (rest := rest) rfl gone
  simp only [Memory.leave,done.scopes,scope,Table.scope,List.map_append,List.map_map,List.foldl_append]
  change (zs.map Item.root).foldl retireLocal
    (sc.owned.foldl retireLocal {mid with scopes := rest}) = _
  rw [skip]
  exact eq

theorem cleanupTail (destroy : T.Destructor p)
    (order : let S := T.sum table
             Memory.interleaveExits (S.scope (ys ++ zs.map Sum.inr)).owned
               (S.scope (ys ++ zs.map Sum.inr)).exits = ys.map S.entry) :
    let S := T.sum table
    let xs := ys ++ zs.map Sum.inr
    ∀ {m : Memory} {rest : List Scope} {γ : GName} {k : Code} {vs : Stack},
      (∀ a ∈ xs, S.valid m a) → m.scopes = S.scope xs :: rest →
      (Memory.mk m.blocks rest).constantFloor = none →
      m.blocks.size + S.charge xs ≤ 2^31 → S.separate xs →
      Rule γ p (.live (.leave :: k) vs m) m (S.bundle γ xs) k vs
        (fun e out _ => iprop(⌜e = .fall ∧ Remaining S.book xs rest m out (S.charge xs)⌝)) := by
  intro S xs m rest γ k vs live scope rt room apart
  obtain ⟨front,back,disjoint⟩ := List.pairwise_append.mp apart
  have head : ∀ a ∈ ys, S.valid m a := fun a h => live a (List.mem_append_left _ h)
  have space : m.blocks.size + S.charge ys ≤ 2^31 := by
    change m.blocks.size + S.charge (ys ++ zs.map Sum.inr) ≤ 2^31 at room
    rw [Table.charge_append] at room
    omega
  have emit := Table.exitPrefix (p := p) (k := k) (vs := vs) live scope order
  have prefixRule := Table.Destructor.all (γ := γ) (k := .expire :: k) (vs := vs)
    (Table.Destructor.sum destroy discharge) head front space
  refine Rule.consequence (P := iprop(S.bundle γ ys ∗ S.bundle γ (zs.map Sum.inr))) ?_
    Table.split (fun _ _ _ => .rfl)
  intro hist post frame next
  apply emit.wp
  refine (prefixRule.frame (S.bundle γ (zs.map Sum.inr))) hist post frame ?_
  intro e mid w
  iintro ⟨W,⟨%facts,A⟩,F⟩
  obtain ⟨rfl,done⟩ := facts
  have alive : ∀ a ∈ zs.map Sum.inr, S.valid mid a := by
    intro a ha
    have prior := live a (List.mem_append_right ys ha)
    have initialized : m.blocks[0]? = some none ∧ m.constantFloor = none := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨prior.zero,prior.runtime⟩
    refine S.keep prior ?_ ?_ ?_
    · intro j own
      refine done.keep j (S.book.bound prior own) ?_
      rintro ⟨b,hb,other⟩
      exact disjoint b hb a ha j other own
    · refine (done.keep _ (Array.getElem?_eq_some_iff.mp initialized.1).choose ?_).trans initialized.1
      rintro ⟨b,hb,taken⟩
      obtain ⟨_,present⟩ := S.present (head _ hb) taken
      cases present.symm.trans initialized.1
    · simpa [Memory.constantFloor,done.scopes] using initialized.2
  obtain ⟨last,left⟩ := drainFacts alive back rest
  have result := done.append last
  let out := {(drain mid zs) with scopes := rest}
  have finish : To p (.live (.expire :: k) vs mid) (.live k vs out) := by
    unfold out
    rw [← leaveTail done scope left]
    exact Segment.one rfl rfl
  have shift : heap γ (drain mid zs) ⊢ heap γ out := heap.transport (fun _ _ h => h) rt
  simp only [resume]
  iapply wp_update
  imod drainHeap alive back $$ [$W $A] with W
  imodintro
  ihave W := shift $$ W
  iapply finish.wp (next .fall out w)
  iframe W F
  ipureintro
  exact ⟨rfl,rfl,result.size,result.keep,result.only⟩

theorem cleanupLast (destroy : T.Destructor p)
    (order : let S := T.sum table
             Memory.interleaveExits (S.scope (ys ++ [.inr a])).owned
               (S.scope (ys ++ [.inr a])).exits = ys.map S.entry) :
    let S := T.sum table
    let xs := ys ++ [.inr a]
    ∀ {m : Memory} {rest : List Scope} {γ : GName} {k : Code} {vs : Stack},
      (∀ a ∈ xs, S.valid m a) → m.scopes = S.scope xs :: rest →
      (Memory.mk m.blocks rest).constantFloor = none →
      m.blocks.size + S.charge xs ≤ 2^31 → S.separate xs →
      Rule γ p (.live (.leave :: k) vs m) m (S.bundle γ xs) k vs
        (fun e out _ => iprop(⌜e = .fall ∧ Remaining S.book xs rest m out (S.charge xs)⌝)) :=
  cleanupTail (ys := ys) (zs := [a]) destroy order

end Scalar
end Theseus.Framework.Automatic

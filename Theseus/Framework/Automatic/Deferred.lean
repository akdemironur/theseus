import Theseus.Framework.Automatic.Composition
import Theseus.Framework.Borrowed

/-! Automatic signed integers in a heterogeneous lexical scope. The table
retains the ownership token and the value separately. Reading borrows the
slot for one evaluation, and scope exit consumes both resources. -/

noncomputable section
namespace Theseus.Framework.Automatic.Scalar
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Item where
  id : String
  root : Nat
  value : Int

structure Valid (m : Memory) (a : Item) : Prop where
  live : ∃ b, m.blocks[a.root]? = some (some b) ∧ Library.ScalarExit.Simple b
  zero : m.blocks[0]? = some none
  runtime : m.constantFloor = none

theorem Valid.nonzero {m : Memory} {a : Item} (h : Valid m a) : a.root ≠ 0 := by
  obtain ⟨_,live,_⟩ := h.live
  intro eq
  rw [eq,h.zero] at live
  cases live

def resource (γ : GName) (a : Item) : Assertion := iprop(
  owner γ a.root .auto .int 1 ∗ integer γ ⟨a.root,0⟩ 0 a.value)

def table : Table Item where
  id := Item.id
  root := Item.root
  owned a := [a.root]
  dtor _ := none
  resource := resource
  valid := Valid
  cost _ := 0
  contains _ := .head _
  active h := by
    obtain ⟨b,live,ok⟩ := h.live
    exact ⟨b,live,ok.2.2.1⟩
  present h mem := by
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨b,live,_⟩ := h.live
    exact ⟨b,live⟩
  keep h same zero rt := by
    obtain ⟨b,live,ok⟩ := h.live
    exact ⟨⟨b,(same _ (.head _)).trans live,ok⟩,zero,rt⟩

theorem released {m : Memory} {a : Item} (h : Valid m a) :
    table.Step a m (Library.Dynamic.released m a.root) := by
  obtain ⟨b,live,_⟩ := h.live
  have size := Library.Dynamic.released_size (m := m) (j := a.root)
  refine ⟨rfl,size,(Library.Dynamic.released_other m (Ne.symm h.nonzero)).trans h.zero,
    h.runtime,?_,?_,fun _ _ hi => by rw [size] at hi; omega⟩
  · intro i _ outside
    exact Library.Dynamic.released_other m (fun eq => outside (List.mem_singleton.mpr eq))
  · intro i mem
    obtain rfl := List.mem_singleton.mp mem
    exact Library.Dynamic.released_at live

theorem revoke {m : Memory} {a : Item} {γ : GName} (h : Valid m a) :
    heap γ m ∗ resource γ a ⊢ |==> heap γ (Library.Dynamic.released m a.root) := by
  unfold resource
  iintro ⟨W,O,X⟩
  ihave %proof := owner_agreement $$ [$W $O]
  obtain ⟨b,alloc⟩ := proof
  have retire := retire_array (γ := γ) (xs := [a.value]) (g := 0) alloc
    (Library.Dynamic.released_at alloc.present) (fun _ => Library.Dynamic.released_other m) h.runtime
  have singleton : integer γ ⟨a.root,0⟩ 0 a.value ⊢ slice γ ⟨a.root,0⟩ 0 [a.value] := by
    simp only [slice]
    iintro C
    iframe
  ihave S := singleton $$ X
  iapply retire $$ [$W $O $S]

theorem discharge {p : Program} : table.Destructor p := by
  intro m γ k vs a h _
  change Valid m a at h
  obtain ⟨b,live,simple⟩ := h.live
  refine Rule.lift (out := Library.Dynamic.released m a.root) (exit := .fall)
    (Library.ScalarExit.destroy simple h.nonzero live) ?_
  change iprop(heap γ m ∗ resource γ a ⊢ _)
  iintro ⟨W,A⟩
  imod revoke h $$ [$W $A] with W
  imodintro
  iframe W
  ipureintro
  exact ⟨rfl,released h⟩

theorem declare {p : Program} {n : Nat} {id pos : String} {x : Int}
    (fit : Fits x) (room : n < 2^31) :
    table.Introduction p n (.seq [.decl ⟨id,.int,false⟩ (.lit ⟨.int,.prvalue,pos⟩ x)])
      ⟨id,n,x⟩ 1 := by
  intro m sc rest γ k scopes size zero rt _ _
  subst n
  let site := Indexed.Automatic.Site.mk id m.blocks sc rest
  let out := site.install (site.liveInt x)
  have nz : m.blocks.size ≠ 0 := Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp zero).choose
  have before : site.before = m := by
    simp only [site,Indexed.Automatic.Site.before,← scopes]
  have run := Indexed.Automatic.Site.declareInt (p := p) (s := site) (loc := pos) nz room fit k []
  have issue := Indexed.Automatic.Site.intIssue (γ := γ) (z := x) (s := site) nz (by rwa [before])
  rw [before] at run issue
  refine Rule.lift (exit := .fall) (out := out) run ?_
  iintro ⟨W,-⟩
  imod issue $$ W with ⟨W,O,X⟩
  imodintro
  unfold out
  iframe W
  isplitl []
  · ipureintro
    have runtime : out.constantFloor = none := by
      change site.before.constantFloor = none
      rwa [before]
    have count : out.blocks.size = m.blocks.size + 1 := Array.size_push _
    have same : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? := by
      intro j lt
      simp [out,site,Indexed.Automatic.Site.install,Array.getElem?_push,Nat.ne_of_lt lt]
    refine ⟨rfl,rfl,rfl,runtime,?_,count,fun j h _ => same j h,?_,?_⟩
    · intro a mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨⟨_,site.present _,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,
        (same 0 (Nat.pos_of_ne_zero nz)).trans zero,runtime⟩
    · rintro j ⟨a,mem,_⟩
      cases mem
    · intro j b ge alive
      have lt : j < out.blocks.size := (Array.getElem?_eq_some_iff.mp alive).choose
      exact ⟨_,.head _,List.mem_singleton.mpr (show j = m.blocks.size from by omega)⟩
  have take : slice γ site.addr 0 [x] ⊢ integer γ ⟨m.blocks.size,0⟩ 0 x := by
    simp only [slice,site,Indexed.Automatic.Site.addr]
    iintro ⟨X,-⟩
    iexact X
  ihave H := take $$ X
  simp only [Table.bundle,table,resource]
  iframe

theorem read {p : Program} {i l : Info} {n j : Nat} {id : String} {x : Int} :
    table.Operation p id ⟨id,j,x⟩ n (.cast i "LValueToRValue" (.var l id)) (.num x) ⟨id,j,x⟩ 0 := by
  intro m γ k vs h lookup _ _ rt _
  have access : heap γ m ∗ table.bundle γ [⟨id,j,x⟩] ⊢
      ⌜Eval p (.cast i "LValueToRValue" (.var l id)) m (.num x) m⌝ := by
    simp only [Table.bundle,table,resource]
    iintro ⟨W,⟨-,X⟩,-⟩
    ihave %fact := Indexed.agreement $$ [$W $X]
    obtain ⟨b,slot⟩ := fact
    ipureintro
    exact eval_read (Eval.var lookup) slot (by intro eq; cases eq)
  apply Rule.inspect access
  intro proof
  refine Rule.lift (out := m) (exit := .value (.num x)) (proof k vs) ?_
  unfold Table.localEffect
  iintro ⟨W,A⟩
  imodintro
  iframe W A
  ipureintro
  refine ⟨rfl,rfl,rfl,rt,?_,rfl,fun _ _ _ => rfl,fun _ owns => .inl owns,?_⟩
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact h
  · exact fun z b ge live => False.elim (Nat.not_lt.mpr ge (Array.getElem?_eq_some_iff.mp live).choose)

end Scalar

/-! Memory.interleaveExits ends at the oldest scheduled destructor.
Any older scalar locals retire in the final expire instruction. The
following laws keep their resources through every explicit action,
then account for the whole trailing group at that single transition. -/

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

private def drain (m : Memory) : List Item → Memory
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

-- The same retirement order proves what remains in the table, how
-- Memory.leave computes the blocks, and how to release their ownership.
private theorem drainFacts {γ : GName} (live : ∀ a ∈ zs.map Sum.inr, (T.sum table).valid m a)
    (apart : (T.sum table).separate (zs.map Sum.inr)) (rest : List Scope) :
    (T.sum table).Cleared (zs.map Sum.inr) m (drain m zs) ∧
    (zs.map Item.root).foldl retireLocal {m with scopes := rest} =
      {(drain m zs) with scopes := rest} ∧
    (heap γ m ∗ (T.sum table).bundle γ (zs.map Sum.inr) ⊢ |==> heap γ (drain m zs)) := by
  induction zs generalizing m with
  | nil =>
    refine ⟨⟨rfl,rfl,fun _ _ _ => rfl,fun _ _ h => ⟨h,by simp [Ledger.owns]⟩⟩,rfl,?_⟩
    rw [drain]
    iintro ⟨W,-⟩
    imodintro
    iexact W
  | cons a zs ih =>
    rw [List.map_cons] at live apart
    obtain ⟨different,sep⟩ := List.pairwise_cons.mp apart
    have head : Valid m a := live _ (.head _)
    have step := (Table.Inclusion.inr T table).step (released head)
    have keep := Table.remaining (fun b w => live b (.tail _ w)) different step
    obtain ⟨done,eq,release⟩ := ih keep sep
    refine ⟨done.cons step,?_,?_⟩
    · rw [List.map_cons,List.foldl_cons,retireLive head,drain]
      exact eq
    rw [List.map_cons,Table.bundle,drain,show (T.sum table).resource γ (.inr a) = resource γ a from rfl]
    iintro ⟨W,A,Tail⟩
    imod revoke head $$ [$W $A] with W
    iapply release $$ [$W $Tail]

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
    (T.sum table).Dispose p (ys ++ zs.map Sum.inr) := by
  let S := T.sum table
  intro m rest γ k vs live scope rt room apart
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
  obtain ⟨last,left,release⟩ := drainFacts (γ := γ) alive back rest
  have result := done.append last
  let out := {(drain mid zs) with scopes := rest}
  have finish : To p (.live (.expire :: k) vs mid) (.live k vs out) := by
    unfold out
    rw [← leaveTail done scope left]
    exact Segment.one rfl rfl
  have shift : heap γ (drain mid zs) ⊢ heap γ out := heap.transport (fun _ _ h => h) rt
  simp only [resume]
  iapply wp_update
  imod release $$ [$W $A] with W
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
    (T.sum table).Dispose p (ys ++ [.inr a]) :=
  cleanupTail (ys := ys) (zs := [a]) destroy order

end Scalar

end Theseus.Framework.Automatic

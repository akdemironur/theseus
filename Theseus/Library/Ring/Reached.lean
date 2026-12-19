import Theseus.Library.Ring.PushRule
import Theseus.Logic.CheckedBatch

/-! Recover a ring from the implicit receiver in a reachable
invocation. Field names determine the storage addresses. The depth
selects an example prefix and has no role in the symbolic rules. -/
namespace Theseus.Library.Ring.Reached
open Logic Logic.Indexed Circular

def advanceState (p : Program) : Nat → State → State
  | 0,s => s
  | n+1,s => match step p s with
    | some (_,t) => advanceState p n t
    | none => s

theorem path (p : Program) (n : Nat) (s : State) :
    Reaches p .all s (advanceState p n s) := by
  induction n generalizing s with
  | zero => exact .refl
  | succ n ih =>
    rw [advanceState]
    split
    · exact .cons (step_sound (by assumption)) (ih _)
    · exact .refl

def receiver? (m : Memory) (a : Addr) (name : String) :
    Option {b : Block // Receiver m a b name} := do
  match hb : m.blocks[a.block]? with
  | some (some b) =>
    if h : a.block ≠ 0 ∧ a.index < b.size ∧ b.ty = some (.record name) ∧
        b.phase = .live ∧ b.elements = none ∧ b.derivedRoot = none ∧ m.constantFloor = none then
      return ⟨b,by
        obtain ⟨nz,bound,ty,ph,el,der,rt⟩ := h
        exact ⟨nz,hb,bound,ty,ph,el,der,rt⟩⟩
    else none
  | _ => none

def field? (b : Block) (name : String) : Option {a : Addr // Counts.binding b name a} := do
  match hf : b.fields.find? (·.id == name) with
  | none => none
  | some f =>
    match hd : f.binding with
    | none => none
    | some a => return ⟨a,f,hf,hd⟩

def base? (m : Memory) (d : Addr) (n : Nat) : Option {a : Addr // Range m a n} := do
  let some b ← m.blocks[d.block]? | none
  let .ptr a := b.cells.getD d.index b.fill | none
  match hc : m.blocks[a.block]? with
  | some (some c) =>
    if h : a.block ≠ 0 ∧ c.ty = some .int ∧ c.elements = none ∧ a.index+n ≤ c.size ∧
        m.constantFloor = none then
      return ⟨a,h.1,⟨c,hc,h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩
    else none
  | _ => none

def inspect (m : Memory) (a : Addr) (n : Nat) :
    Option {s : Site // Live s n m ∧ s.loc = a} := do
  let header ← receiver? m a ringName
  let used ← field? header.val sizeId
  let limit ← field? header.val capacityId
  let front ← field? header.val headId
  let data ← field? header.val dataId
  let base ← base? m data.val n
  let popper ← field? header.val popperId
  let empty ← receiver? m popper.val popperName
  if h : header.val.arraySite = none ∧ front.val.block ≠ used.val.block ∧
      front.val.block ≠ limit.val.block ∧ used.val.block ≠ limit.val.block ∧
      empty.val.arraySite = none ∧ 0 < n ∧ n ≤ 2^32 then
    let counts : Counts := ⟨a,used.val,limit.val,0,0⟩
    let indices : Indices := ⟨counts,front.val,0,h.2.1⟩
    let s : Site := ⟨indices,data.val,0,popper.val,base.val,0,h.2.2.1,h.2.2.2.1⟩
    return ⟨s,⟨⟨header.val,empty.val,
      ⟨⟨header.property,h.1,used.property,limit.property⟩,front.property,data.property⟩,
      popper.property,empty.property,h.2.2.2.2.1⟩,base.property,h.2.2.2.2.2⟩,rfl⟩
  else none

def plain : Instr → Bool
  | .register .. | .destroyMembers .. | .endObject .. => false
  | _ => true

theorem ordinary {k : Code} (h : k.all plain) : Object.Ordinary k := by
  induction k with
  | nil => intro m v; rfl
  | cons cmd k ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp (show plain cmd && k.all plain from h)
    have tail := ih rest
    intro m v
    cases cmd <;> first | exact tail m v | cases first

def elements (a : Addr) (g : Nat) : List Int → Batch
  | [] => []
  | x :: xs => (cellKey a,.cell g .int .live (.num x)) :: elements (advance a 1) g xs

def stateBatch (s : Site) (q : Buffer Int) : Batch :=
  [(cellKey s.data,.cell s.dataGen (.ptr .int) .live (.ptr s.base)),
   (cellKey s.front,.cell s.frontGen .ulong .live (.num q.head)),
   (cellKey s.used,.cell s.usedGen .ulong .live (.num q.count)),
   (cellKey s.limit,.cell s.limitGen .ulong .live (.num q.capacity)),
   (ownerKey s.loc.block,.owner .auto (.record ringName) 1),
   (ownerKey s.data.block,.owner .member (.ptr .int) 1),
   (ownerKey s.front.block,.owner .member .ulong 1),
   (ownerKey s.used.block,.owner .member .ulong 1),
   (ownerKey s.limit.block,.owner .member .ulong 1),
   (ownerKey s.popper.block,.owner .member (.record popperName) 1),
   (ownerKey s.base.block,.owner .auto .int q.capacity)] ++ elements s.base s.gen q.cells

def batch (s : Site) (q : Buffer Int) (d : Addr) (x : Int) : Batch :=
  (cellKey d,.cell 0 .int .live (.num x)) :: stateBatch s q

structure Call (form : Overload) (q : Buffer Int) (x : Int) (st : State) where
  site : Site
  m : Memory
  d : Addr
  i : Info
  k : Code
  invoked : st = .live (.invoke i form.name [0,1] :: k) [.loc d,.ptr site.loc] m
  live : Live site q.capacity m
  outside : site.outside d
  phase : Object.Ordinary k
  space : m.blocks.size + 18 ≤ 2^31
  unique : ((batch site q d x).map Prod.fst).Nodup
  held : (checkBatch m (batch site q d x)).isSome

def call? (form : Overload) (q : Buffer Int) (x : Int) (st : State) :
    Option (Call form q x st) := do
  match hs : st with
  | .live (.invoke i fn [0,1] :: k) [.loc d,.ptr a] m =>
    let s ← inspect m a q.capacity
    if h : fn = form.name ∧ k.all plain ∧ m.blocks.size + 18 ≤ 2^31 ∧
        d.block ≠ s.val.base.block ∧ d.block ≠ s.val.loc.block ∧ d.block ≠ s.val.data.block ∧
        d.block ≠ s.val.front.block ∧ d.block ≠ s.val.used.block ∧ d.block ≠ s.val.limit.block ∧
        d.block ≠ s.val.popper.block then
      let xs := batch s.val q d x
      if cert : (xs.map Prod.fst).Nodup ∧ (checkBatch m xs).isSome then
        return ⟨s.val,m,d,i,k,by rw [hs,h.1,s.property.2],s.property.1,h.2.2.2,
          ordinary h.2.1,h.2.2.1,cert.1,cert.2⟩
      else none
    else none
  | _ => none

open Iris Iris.BI
noncomputable section
local bi (IProp CppGF)

variable {form : Overload} {q : Buffer Int} {x : Int} {st : State}
  {γ : GName} {xs : List Int} {p : Program}

theorem element_tickets (a : Addr) (g : Nat) (xs : List Int) :
    tickets γ (elements a g xs) = slice γ a g xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [elements,tickets,ih,slice]; rfl

theorem Call.issue (call : Call form q x st) (rep : Represents q q.capacity xs) :
    heap γ {} ⊢ |==> (heap γ call.m ∗ representation call.site q.capacity γ xs ∗
      integer γ call.d 0 x ∗ owner γ call.site.base.block .auto .int q.capacity) := by
  have grant := issue_checked (γ := γ) call.unique call.held
  simp only [batch,stateBatch,List.cons_append,List.nil_append,tickets,element_tickets] at grant
  unfold representation integer cell owner
  iintro H
  imod grant $$ H with ⟨W,I,D,F,U,L,O,A,B,C,E,T,K,S⟩
  imodintro
  iframe W I K
  iexists q
  unfold ownBuffer fields storage Indices.own Counts.own owner cell
  iframe
  ipureintro
  exact rep

theorem Call.push (call : Call form q x st) (link : Header.Linked library p)
    (xs : List Int) :
    Rule γ p st call.m iprop(representation call.site q.capacity γ xs ∗ integer γ call.d 0 x)
      call.k [] (concrete.afterPush call.site q.capacity γ xs call.d 0 x call.m) := by
  have space : call.m.blocks.size + pushCost q.capacity xs ≤ 2^31 := by
    have := call.space
    unfold pushCost
    split <;> omega
  conv => arg 3; rw [call.invoked]
  exact push_spec form link _ _ xs _ 0 x γ _ call.k [] call.live call.outside
    call.phase space _ [0,1] [.loc call.d,.ptr call.site.loc] rfl

theorem Call.verify (call : Call form q x st) (link : Header.Linked library p)
    (rep : Represents q q.capacity xs) {w : Logic.Word} {post : Post}
    (next : ∀ out, Live call.site q.capacity out →
      Changes call.m out (pushCost q.capacity xs) (pushWrites call.site q.capacity xs) →
      heap γ out ∗ representation call.site q.capacity γ (Model.window q.capacity xs x) ∗
        integer γ call.d 0 x ∗ owner γ call.site.base.block .auto .int q.capacity ⊢
          wp p (.live call.k [.unit] out) (w ++ pushEvents call.m q.capacity xs) post) :
    heap γ {} ⊢ wp p st w post := by
  refine BIBase.Entails.trans ?_ wp_update
  iintro H
  imod call.issue rep $$ H with ⟨H,A,I,K⟩
  imodintro
  iapply call.push (γ := γ) link xs w post (owner γ call.site.base.block .auto .int q.capacity)
    (fun e out ev => by
      dsimp only [View.afterPush,concrete]
      iintro ⟨H,⟨%facts,A,I⟩,K⟩
      obtain ⟨rfl,rfl,live,change⟩ := facts
      simp only [resume]
      iapply next out live change $$ [$H $A $I $K])
  iframe

end
end Theseus.Library.Ring.Reached

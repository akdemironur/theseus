import Spec
import Theseus.SDK

/-! Class and operation identities for a MiniVector with tracked elements. -/
namespace Theseus.Library.Mini

def allocationName := "_ZN10GrowthPlan8allocateEv"
def copyName := "_ZN10GrowthPlan4copyEv"
def trackedCopyName := "_ZN7TrackedC1ERKS_"
def tableCtorName := "_ZN10MiniVectorC1ER10GrowthPlani"
def appendName := "_ZN10MiniVector6appendERK7Tracked"
def growName := "_ZN10MiniVector13copy_and_growEiPK7Tracked"
def assignName := "_ZN10MiniVectoraSEOS_"
def atName := "_ZNK10MiniVector2atEi"
def pushName := "_ZN10MiniVector9push_backERK7Tracked"
def popName := "_ZN10MiniVector8pop_backEv"
def clearName := "_ZN10MiniVector5clearEv"

end Theseus.Library.Mini

/-! Index and growth laws for a table of live pointer slots.
A null spare slot owns no element. Each element has its own identity. -/
namespace Theseus.Library.Mini
open Logic

def apart (xs ys : List Item) := ∀ j, inside xs j → ¬inside ys j
def grow (n : Nat) := min limit (if 2*n = 0 then 1 else 2*n)

variable {xs ys : List Item} {x y : Item} {i j n cap : Nat}

theorem grow_bounds (space : n < limit) : n < grow n ∧ grow n ≤ limit := by
  unfold grow
  split <;> omega

theorem grow_fits (space : n < limit) : Fits (2*(n : Int)) ∧ Fits (grow n : Int) := by
  have le := (grow_bounds space).2
  unfold limit at *
  unfold Fits
  omega

theorem byte_bounds (legal : cap ≤ limit) :
    cap < 2^32 ∧ 8*cap < 2^63 ∧ ∀ i ≤ cap, 8*i ≤ 8*cap ∧ (8*i)%8 = 0 := by
  unfold limit at legal
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  exact ⟨by omega,by simp⟩

theorem slots_length (space : xs.length ≤ cap) : (slots xs cap).length = cap := by
  simp [slots]; omega

theorem slots_live (atIndex : xs[i]? = some x) (cap : Nat) :
    (slots xs cap)[i]? = some x.loc := by
  have hi := (List.getElem?_eq_some_iff.mp atIndex).choose
  rw [slots,List.getElem?_append_left (by simpa using hi)]
  simp [atIndex]

theorem slots_spare (lo : xs.length ≤ i) (hi : i < cap) : (slots xs cap)[i]? = some .null := by
  rw [slots,List.getElem?_append_right (by simpa using lo)]
  simp [List.getElem?_replicate_of_lt (by omega : i-xs.length < cap-xs.length)]

theorem slots_push (space : xs.length < cap) (x : Item) :
    (slots xs cap).set xs.length x.loc = slots (xs ++ [x]) cap := by
  simp only [slots,List.set_append_right (s := xs.map Item.loc) xs.length x.loc (by simp),List.length_map,List.map_append,
    List.map_cons,List.map_nil,List.length_append,List.length_singleton,Nat.sub_self]
  rw [show cap-xs.length = (cap-(xs.length+1))+1 by omega,List.replicate_succ]
  simp

theorem slots_pop (space : xs.length < cap) (x : Item) :
    (slots (xs ++ [x]) cap).set xs.length .null = slots xs cap := by
  rw [← slots_push space,List.set_set]
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp (slots_spare (Nat.le_refl _) space)
  rw [← eq, List.set_getElem_self lt]

theorem slots_nonnull (positive : ∀ x ∈ xs, x.root ≠ 0) (hi : i < cap) :
    (slots xs cap)[i]? ≠ some .null ↔ i < xs.length := by
  constructor
  · exact fun ne => Nat.lt_of_not_ge (fun lo => ne (slots_spare lo hi))
  · intro lt
    rw [slots_live (List.getElem?_eq_getElem lt)]
    exact fun eq => positive _ (List.getElem_mem lt) (congrArg Addr.block (Option.some.inj eq))

theorem separated.distinct (h : separated xs) : (xs.map Item.root).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih tail⟩
    rintro mem
    obtain ⟨y,inList,eq⟩ := List.mem_map.mp mem
    exact head y inList x.root ⟨Nat.le_refl _,by omega⟩ (by unfold Item.owns; omega)

theorem apart.invalidated (h : apart xs ys) (borrow : x ∈ xs) :
    x.loc ∉ ys.map Item.loc := by
  rintro hit
  obtain ⟨z,mem,same⟩ := List.mem_map.mp hit
  have eq : z.root = x.root := congrArg Addr.block same
  exact h x.root ⟨x,borrow,Nat.le_refl _,by omega⟩ ⟨z,mem,by unfold Item.owns; omega⟩

end Theseus.Library.Mini

/-! Identities and state exposed at operation boundaries. The vector, its
plan and the dynamically owned elements are separate objects. A successful
growth can preserve values while replacing all borrowed identities. -/
namespace Theseus.Library.Mini
open Logic

namespace State

def empty (p : Plan) : State := ⟨p,0,[],0⟩

structure Legal (q : State) : Prop where
  space : q.size ≤ q.cap
  limit : q.cap ≤ Mini.limit
  representable : ∀ x ∈ q.items, Fits x.value
  separate : separated q.items
  distinct : ¬inside q.items q.table

/-- A valid borrow records the item's identity, value and index. -/
def Borrow (q : State) (i : Nat) (x : Item) := q.items[i]? = some x

variable {q : State} {i : Nat} {x : Item}
theorem Borrow.within (h : q.Borrow i x) : i < q.size :=
  (List.getElem?_eq_some_iff.mp h).choose

theorem Borrow.mem (h : q.Borrow i x) : x ∈ q.items :=
  List.mem_of_getElem? h

theorem Borrow.read (h : q.Borrow i x) : q.contents[i]? = some x.value := by
  unfold Borrow at h
  simp only [contents,values,List.getElem?_map,h,Option.map_some]

theorem Borrow.append (h : q.Borrow i x) (y : Item) :
    Borrow {q with items := q.items ++ [y]} i x := by
  simp only [Borrow,List.getElem?_append_left h.within]
  exact h

theorem Borrow.expired {next : State} (h : q.Borrow i x) (disjoint : apart q.items next.items) :
    ∀ j y, next.Borrow j y → y.loc ≠ x.loc := by
  intro j y b same
  exact disjoint.invalidated h.mem (List.mem_map.mpr ⟨y,b.mem,same⟩)

theorem empty_legal (p : Plan) : (empty p).Legal :=
  ⟨Nat.le_refl _,Nat.zero_le _,by simp [empty],.nil,by simp [empty,inside]⟩

end State
end Theseus.Library.Mini

/-! The failure plan is external to the vector. An attempted charge
either leaves a negative budget alone, consumes one positive credit,
or throws at zero. Destructor counts remain representable. -/
namespace Theseus.Library.Mini
open Logic

inductive Charge where
  | allocation
  | copy
  deriving DecidableEq, Repr

def Charge.name : Charge → String
  | .allocation => allocationName
  | .copy => copyName

def Charge.code : Charge → Int
  | .allocation => 71
  | .copy => 72

def Charge.address (c : Charge) (q : Plan) : Addr :=
  ⟨q.root + (match c with | .allocation => 1 | .copy => 2),0⟩

namespace Budget

def initial : Budget := ⟨-1,-1,0⟩

def Legal (b : Budget) := Fits b.allocations ∧ Fits b.copies ∧ Fits b.destroyed

def left (b : Budget) : Charge → Int
  | .allocation => b.allocations
  | .copy => b.copies

def replace (b : Budget) (c : Charge) (z : Int) : Budget :=
  match c with
  | .allocation => {b with allocations := z}
  | .copy => {b with copies := z}

def spend (b : Budget) (c : Charge) :=
  if 0 < b.left c then b.replace c (b.left c - 1) else b

def record (b : Budget) :=
  if b.destroyed < 2147483647 then {b with destroyed := b.destroyed + 1} else b

variable {b : Budget} {c : Charge} {n : Nat}

theorem initial_legal : initial.Legal := by unfold initial Legal Fits; decide

theorem Legal.left_fits (ok : b.Legal) (c : Charge) : Fits (b.left c) := by
  cases c
  · exact ok.1
  · exact ok.2.1

theorem Legal.spend (ok : b.Legal) (c : Charge) : (b.spend c).Legal := by
  unfold Budget.spend
  split
  · cases c <;> simp only [Legal,Fits,replace,left] at * <;> omega
  · exact ok

theorem Legal.record (ok : b.Legal) : b.record.Legal := by
  unfold Budget.record
  split
  · simp only [Legal,Fits] at *
    omega
  · exact ok

theorem disabled (h : b.left c < 0) : b.spend c = b := ite_eq_right (by omega)

theorem remaining (h : 0 < b.left c) : (b.spend c).left c = b.left c - 1 := by
  rw [spend,ite_eq_left h]
  cases c <;> rfl

theorem untouched (b : Budget) : (b.spend .allocation).copies = b.copies ∧
    (b.spend .copy).allocations = b.allocations ∧ (b.spend c).destroyed = b.destroyed := by
  cases c <;> simp only [spend] <;> split <;> split <;> exact ⟨rfl,rfl,rfl⟩

/-- Exactly the first n attempts succeed under a nonnegative budget n. -/
inductive Successes (c : Charge) : Budget → Nat → Budget → Prop where
  | nil (b : Budget) : Successes c b 0 b
  | step {b out : Budget} {n : Nat} : b.left c ≠ 0 → Successes c (b.spend c) n out →
      Successes c b (n+1) out

theorem until_failure (h : b.left c = n) :
    ∃ out, Successes c b n out ∧ out.left c = 0 := by
  induction n generalizing b with
  | zero => exact ⟨_,.nil _,h⟩
  | succ n ih =>
    have pos : 0 < b.left c := by omega
    obtain ⟨out,ok,none⟩ := ih (b := b.spend c) (by rw [remaining pos,h]; omega)
    exact ⟨out,.step (by omega) ok,none⟩

theorem disabled_success (h : b.left c < 0) (n : Nat) : Successes c b n b := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .step (by omega) (by rw [disabled h]; exact ih)

theorem no_extra {out : Budget} (h : Successes c b n out) (finite : 0 ≤ b.left c) :
    out.left c = b.left c - n ∧ 0 ≤ out.left c := by
  induction h with
  | nil => simp [finite]
  | @step b out n ok tail ih =>
    have pos : 0 < b.left c := by omega
    have step := remaining pos
    obtain ⟨eq,valid⟩ := ih (by omega)
    exact ⟨by omega,valid⟩

end Budget
end Theseus.Library.Mini

/-! Calls that free existing objects, modify other owned objects and
retire every private slot. Sequential composition tracks all released
blocks, including when earlier holes occur in the next call's frame. -/
namespace Theseus.Library

structure Reclaim (m out : Memory) (cost : Nat) (written expired : Nat → Prop) : Prop where
  scopes : out.scopes = m.scopes
  runtime : out.constantFloor = none
  size : out.blocks.size = m.blocks.size + cost
  holes : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  dead : ∀ j : Nat, m.blocks[j]? = some none → out.blocks[j]? = some none
  freed : ∀ j : Nat, expired j → out.blocks[j]? = some none
  same : ∀ j : Nat, j < m.blocks.size → ¬written j → out.blocks[j]? = m.blocks[j]?

namespace Reclaim
open Logic Logic.Indexed

variable {m mid out : Memory} {d n : Nat} {W V E F : Nat → Prop}
  {a : Addr} {b : Block} {g : Nat} {t : Ty} {v : Value}

theorem refl (rt : m.constantFloor = none) : Reclaim m m 0 W (fun _ => False) :=
  ⟨rfl,rt,rfl,by omega,fun _ h => h,fun _ bad => bad.elim,fun _ _ _ => rfl⟩

theorem write (h : Slot m a b g t .live v) (next : Value) (ok : W a.block) :
    Reclaim m (put m a b next) 0 W (fun _ => False) := by
  have change := Changes.write h next ok
  exact ⟨rfl,h.runtime,change.size,change.retired,change.dead,fun _ bad => bad.elim,change.same⟩

theorem mono (h : Reclaim m out d W E) (add : ∀ j, W j → V j) (drop : ∀ j, F j → E j) :
    Reclaim m out d V F :=
  {h with freed := fun j e => h.freed j (drop j e),
          same := fun j lt outside => h.same j lt (fun w => outside (add j w))}

theorem trans (h : Reclaim m mid d W E) (next : Reclaim mid out n W F) :
    Reclaim m out (d+n) W (fun j => E j ∨ F j) := by
  have size := h.size
  refine ⟨next.scopes.trans h.scopes,next.runtime,by rw [next.size,size,Nat.add_assoc],?_,
    fun j hd => next.dead j (h.dead j hd),?_,?_⟩
  · intro j lo hi
    rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
    · exact next.dead j (h.holes j lo lt)
    · exact next.holes j ge hi
  · rintro j (left|right)
    · exact next.dead j (h.freed j left)
    · exact next.freed j right
  · intro j lt outside
    exact (next.same j (by omega) outside).trans (h.same j lt outside)

theorem then_write (h : Reclaim m mid d W E) (slot : Slot mid a b g t .live v)
    (next : Value) (ok : W a.block) : Reclaim m (put mid a b next) d W E :=
  (h.trans (write slot next ok)).mono (fun _ a => a) (fun _ e => .inl e)

end Reclaim
end Theseus.Library

/-! Public state and observable effects of shrinking operations.
A release word names each destructor entry including the identity and
generation of its element. The budget's saturated count is separate. -/
namespace Theseus.Library.Mini
open Logic

def State.push (q : State) (x : Item) := {q with items := q.items ++ [x]}
def State.cleared (q : State) := {q with items := []}
def counted (b : Budget) (xs : List Item) : Budget := xs.reverse.foldl (fun b _ => b.record) b

variable {s : Site} {q : State} {r : Plan} {x y : Item} {xs : List Item}
  {j i : Nat} {b : Budget}

@[simp] theorem releases_empty : releases [] = [] := rfl

@[simp] theorem releases_push : releases (xs ++ [x]) = x.entry :: releases xs := by
  simp [releases]

@[simp] theorem counted_empty : counted b [] = b := rfl

@[simp] theorem counted_push : counted b (xs ++ [x]) = counted b.record xs := by
  simp [counted]

theorem counted_legal (ok : b.Legal) (xs : List Item) : (counted b xs).Legal := by
  unfold counted
  induction xs.reverse generalizing b with
  | nil => exact ok
  | cons x xs ih => exact ih ok.record

theorem releases_once (sep : separated xs) : (releases xs).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_reverse.mpr
  refine sep.imp ?_
  intro a b distinct eq
  have same : b.root = a.root := congrArg Addr.block (congrArg RollbackTrace.Ticket.addr
    (RollbackTrace.Event.entered.inj eq))
  exact distinct a.root (by simp [Item.owns]) (by simp [Item.owns,same])

theorem State.inside_push : inside (q.push x).items j ↔ inside q.items j ∨ x.owns j := by
  simp [State.push,inside,or_and_right,exists_or]

theorem State.push_size (q : State) (x : Item) : (q.push x).size = q.size+1 := by
  simp [State.push,State.size]

theorem State.owns_push : (q.push x).owns s j ↔ q.owns s j ∨ x.owns j := by
  simp only [State.owns,State.dynamic,State.inside_push,or_assoc]
  rfl

theorem State.touches_push : (q.push x).touches s j ↔ q.touches s j ∨ x.owns j := by
  rw [State.touches,State.touches,State.owns_push,or_assoc,or_assoc]
  exact or_congr Iff.rfl or_comm

theorem State.Legal.before (h : (q.push x).Legal) : q.Legal := by
  have space := h.space
  rw [State.push_size] at space
  exact ⟨Nat.le_of_lt space,h.limit,fun y mem => h.representable y (List.mem_append_left _ mem),
    (List.pairwise_append.mp h.separate).1,
    fun hit => h.distinct (State.inside_push.mpr (.inl hit))⟩

theorem State.Legal.fresh (h : (q.push x).Legal) (hit : x.owns j) : ¬ inside q.items j := by
  rintro ⟨y,mem,owns⟩
  exact (List.pairwise_append.mp h.separate).2.2 y mem x (.head _) j owns hit

theorem State.Borrow.kept (borrow : (q.push x).Borrow i y) (lt : i < q.size) :
    q.Borrow i y := by
  unfold State.Borrow State.push at borrow
  rw [List.getElem?_append_left lt] at borrow
  exact borrow

theorem State.removed (h : (q.push x).Legal) : ∀ i y, q.Borrow i y → y.loc ≠ x.loc := by
  intro i y mem eq
  have same : y.root = x.root := congrArg Addr.block eq
  exact h.fresh (j := x.root) (by simp [Item.owns]) ⟨y,mem.mem,by simp [Item.owns,same]⟩

end Theseus.Library.Mini

namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
def Expired (m out : Memory) (E : Nat → Prop) :=
  ∀ j, ((∃ block, m.blocks[j]? = some (some block)) ∧ out.blocks[j]? = some none) ↔ E j
end Theseus.Library.Mini

/-! Discharge an empty lexical scope or a private receiver after an
arbitrary sequence of reclamations. The enclosing continuation observes
the exact holes left by the body and by the call. -/
namespace Theseus.Library
open Logic Logic.Indexed

variable {m out : Memory} {d : Nat} {W E : Nat → Prop} {cls fn : String} {a : Addr}
  {p : Program} {k : Code} {vs : Stack}

theorem Reclaim.block (h : Reclaim m.enter out d W E) (rt : m.constantFloor = none) :
    To p (.live (.leave :: k) vs out) (.live k vs ⟨out.blocks,m.scopes⟩) ∧
    Reclaim m ⟨out.blocks,m.scopes⟩ d W E := by
  refine ⟨?_,rfl,rt,h.size,h.holes,h.dead,h.freed,h.same⟩
  have close : out.leave = ⟨out.blocks,m.scopes⟩ := by
    simp only [Memory.leave,h.scopes,Memory.enter]
    rfl
  rw [← close]
  apply To.leave
  simp only [Memory.actions,h.scopes,Memory.enter]
  rfl

namespace Method

def restored (m out : Memory) : Memory :=
  ⟨out.blocks.setIfInBounds m.blocks.size none,m.scopes⟩

theorem restored_eq {d : Nat} (h : Reclaim (body cls a .none m) out d W E)
    (outside : ¬W m.blocks.size) :
    out.leave.leave = restored m out := by
  have present : out.blocks[m.blocks.size]? = some (some (self cls a)) := by
    rw [h.same _ (by simp [body,Memory.enter,frame,Arg.attach]) outside]
    simp [body,Memory.enter,frame,Arg.attach]
  have leave : out.leave = ⟨out.blocks,scope .none m.blocks.size :: m.scopes⟩ := by
    simp only [Memory.leave,h.scopes,body,Memory.enter,frame]
    rfl
  rw [leave]
  change release ⟨out.blocks,m.scopes⟩ m.blocks.size = _
  exact release_param (t := .ptr (.record cls)) (v := .ptr a) present

theorem finish_call (h : Reclaim (body cls a .none m) out d W E)
    (outside : ¬W m.blocks.size) (notMain : fn ≠ "main") :
    To p (.live (.leave :: .endCall fn .void :: .barrier :: k) vs out)
      (.live k (.unit :: vs) (restored m out)) := by
  have empty : out.actions = [] := by
    simp only [Memory.actions,h.scopes,body,Memory.enter]
    rfl
  have pending : out.leave.actions = [] := by
    simp [Memory.actions,Memory.leave,h.scopes,body,Memory.enter,frame,scope,Memory.noExits]
  refine (To.leave empty).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs) out.leave) ?_ rfl ?_
  · change [fallthrough fn .void (.barrier :: k) vs out.leave] = _
    simp [fallthrough,notMain]
    rfl
  rw [← restored_eq h outside]
  exact (To.leave pending).trans (Segment.one rfl rfl)

theorem restored_change (h : Reclaim (body cls a .none m) out d W E)
    (rt : m.constantFloor = none) : Reclaim m (restored m out) (d+1) W E := by
  have size : out.blocks.size = m.blocks.size+1+d := by
    simpa only [body,frame,Memory.enter,Arg.attach,Array.size_push] using h.size
  have old (j : Nat) (lt : j < m.blocks.size) :
      (restored m out).blocks[j]? = out.blocks[j]? := by
    simp [restored,Nat.ne_of_gt lt]
  have release : (restored m out).blocks[m.blocks.size]? = some none := by
    simp [restored,show m.blocks.size < out.blocks.size by omega]
  refine ⟨rfl,rt,by simp [restored,size];omega,?_,?_,?_,?_⟩
  · intro j lo hi
    simp only [restored,Array.size_setIfInBounds] at hi
    rcases Nat.eq_or_lt_of_le lo with same|below
    · exact same ▸ release
    · simp only [restored,Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt below)]
      apply h.holes j _ hi
      simpa only [body,frame,Memory.enter,Arg.attach,Array.size_push] using Nat.succ_le_of_lt below
  · intro j dead
    have lt := (Array.getElem?_eq_some_iff.mp dead).choose
    exact (old _ lt).trans (h.dead _ ((prior lt).trans dead))
  · intro j released
    by_cases eq : m.blocks.size = j
    · exact eq ▸ release
    · simp only [restored,Array.getElem?_setIfInBounds_ne eq]
      exact h.freed _ released
  · intro j lt notWritten
    exact (old _ lt).trans ((h.same _ (by simp [body,Memory.enter,frame,Arg.attach];omega)
      notWritten).trans (prior lt))

end Method
end Theseus.Library

/-! Receiver cleanup for a call with one by-reference parameter. The
reference does not own its target. Both normal and exceptional returns
retire the receiver even if the body extends the store. -/
namespace Theseus.Library.Method
open Logic Logic.Indexed

structure Returning (m out : Memory) (cls : String) (a : Addr) (arg : Arg) : Prop where
  scopes : out.scopes = (body cls a arg m).scopes
  count : arg.cost = 1
  receiver : out.blocks[m.blocks.size]? = some (some (self cls a))

namespace Returning

variable {m out : Memory} {cls fn : String} {a : Addr} {arg : Arg}
  {p : Program} {k : Code} {vs : Stack} {W : Nat → Prop} {d : Nat} {ex : ExceptionObject}

theorem close (h : Returning m out cls a arg) :
    out.actions = [] ∧ out.leave.actions = [] ∧ out.leave.leave = restored m out := by
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  have leave : out.leave = ⟨out.blocks,scope arg m.blocks.size :: m.scopes⟩ := by
    simp only [Memory.leave,h.scopes,body,Memory.enter,frame]
    rfl
  refine ⟨by simp only [Memory.actions,h.scopes,body,Memory.enter]; rfl,?_,?_⟩
  · simp [leave,Memory.actions,scope,empty]
  rw [leave]
  have owned : arg.owned m.blocks.size = [] := by
    have one := h.count
    cases arg <;> first | rfl | cases one
  simp only [Memory.leave,scope,owned,List.nil_append,List.foldl_cons,List.foldl_nil]
  exact release_param (m := ⟨out.blocks,m.scopes⟩) (t := .ptr (.record cls)) (v := .ptr a) h.receiver

theorem normal (h : Returning m out cls a arg) (notMain : fn ≠ "main") :
    To p (.live (.leave :: .endCall fn .void :: k) vs out)
      (.live k (.unit :: vs) (restored m out)) := by
  obtain ⟨empty,pending,back⟩ := h.close
  refine (To.leave empty).trans ?_
  refine To.step (u := .live (.leave :: k) (.unit :: vs) out.leave) ?_ rfl ?_
  · change [fallthrough fn .void k vs out.leave] = _
    simp [fallthrough,notMain]
    rfl
  rw [← back]
  exact To.leave pending

theorem unwind {rest : Code} (h : Returning m out cls a arg)
    (next : nextUnwind ex rest = .cleanup [.leave] (.endCall fn .void :: k)) :
    To p (.live (.propagate ex :: rest) vs out)
      (.live (.propagate ex :: k) vs (restored m out)) := by
  obtain ⟨empty,pending,back⟩ := h.close
  rw [← back]
  exact (Arguments.propagate (rest := .endCall fn .void :: k) next empty).trans
    (Arguments.propagate rfl pending)

theorem install (h : Returning m out cls a arg) (b : Block) :
    Returning m (Dynamic.install out b) cls a arg ∧
    restored m (Dynamic.install out b) = Dynamic.install (restored m out) b := by
  have lt := (Array.getElem?_eq_some_iff.mp h.receiver).choose
  refine ⟨⟨h.scopes,h.count,by simp [Dynamic.install,Array.getElem?_push,Nat.ne_of_lt lt,h.receiver]⟩,?_⟩
  simp [Dynamic.install,restored,Array.setIfInBounds,Array.set_push,lt,Nat.lt_succ_of_lt lt]

theorem changed (c : Changes (body cls a arg m) out d W) (cost : arg.cost = 1)
    (outside : ¬W m.blocks.size) :
    Returning m out cls a arg ∧ Changes m (restored m out) (d+1) W := by
  have sz : (body cls a arg m).blocks.size = m.blocks.size + 1 := by
    cases arg <;> cases cost <;> simp [body,frame,Memory.enter,Arg.attach]
  have size := c.size
  rw [sz] at size
  have old (j : Nat) (lt : j < m.blocks.size) :
      (restored m out).blocks[j]? = out.blocks[j]? := by
    simp [restored,Nat.ne_of_gt lt]
  refine ⟨⟨c.scopes,cost,?_⟩,rfl,by simp [restored,size];omega,?_,?_,?_,?_⟩
  · rw [c.same _ (by rw [sz];omega) outside]
    cases arg <;> cases cost <;> simp [body,Memory.enter,frame,Arg.attach]
  · intro j lo hi
    simp only [restored,Array.size_setIfInBounds] at hi
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · subst j; simp [restored,show m.blocks.size < out.blocks.size by omega]
    · simp only [restored,Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt lt)]
      exact c.retired j (by rw [sz];omega) hi
  · intro j dead
    have lt := (Array.getElem?_eq_some_iff.mp dead).choose
    exact (old _ lt).trans (c.dead _ ((prior lt).trans dead))
  · intro j b present
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    rw [old _ lt]
    exact c.shape _ b ((prior lt).trans present)
  · intro j lt nw
    exact (old _ lt).trans ((c.same _ (by rw [sz];omega) nw).trans (prior lt))

end Returning
end Theseus.Library.Method

/-! Account for every new block across calls that publish allocations.
The former retired slots remain dead. Newly occupied blocks must be
named by the published footprint. -/
namespace Theseus.Library
open Logic Logic.Indexed

structure Added (m out : Memory) (cost : Nat) (writes live : Nat → Prop) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + cost
  dead : ∀ j : Nat, m.blocks[j]? = some none → out.blocks[j]? = some none
  same : ∀ j, j < m.blocks.size → ¬writes j → out.blocks[j]? = m.blocks[j]?
  holes : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → ¬live j → out.blocks[j]? = some none

namespace Added
variable {m out mid : Memory} {d e : Nat} {W V A B L : Nat → Prop}

theorem changes (h : Changes m out d W) : Added m out d W A :=
  ⟨h.scopes,h.size,h.dead,h.same,fun j lo hi _ => h.retired j lo hi⟩

theorem trans (h : Added m mid d W A) (next : Added mid out e V B)
    (write : ∀ j, j < m.blocks.size → V j → W j) (keep : ∀ j, A j → L j) (add : ∀ j, B j → L j) :
    Added m out (d+e) W L := by
  have size := h.size
  refine ⟨next.scopes.trans h.scopes,by rw [next.size,size,Nat.add_assoc],fun j a =>
    next.dead j (h.dead j a),?_,?_⟩
  · intro j lt nw
    exact (next.same _ (by omega) (fun v => nw (write j lt v))).trans (h.same _ lt nw)
  · intro j lo hi none
    rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
    · exact next.dead _ (h.holes _ lo lt (fun a => none (keep j a)))
    · exact next.holes _ ge hi (fun b => none (add j b))

theorem after (h : Added m mid d W A) (next : Changes mid out e V)
    (write : ∀ j, V j → W j) : Added m out (d+e) W A :=
  h.trans (changes (A := A) next) (fun j _ => write j) (fun _ a => a) (fun _ a => a)

theorem widen (h : Added m out d W A) (incl : ∀ j, W j → V j) : Added m out d V A :=
  {h with same := fun j lt nv => h.same j lt (fun w => nv (incl j w))}

theorem restore {cls : String} {a : Addr} {arg : Method.Arg}
    (h : Added (Method.body cls a arg m) out d W A)
    (one : arg.cost = 1) (outside : ¬W m.blocks.size) :
    Method.Returning m out cls a arg ∧ Added m (Method.restored m out) (d+1) W A := by
  have sz : (Method.body cls a arg m).blocks.size = m.blocks.size + 1 := by
    cases arg <;> cases one <;> simp [Method.body,Method.frame,Memory.enter,Method.Arg.attach]
  have size := h.size
  rw [sz] at size
  have old (j : Nat) (lt : j < m.blocks.size) :
      (Method.restored m out).blocks[j]? = out.blocks[j]? := by
    simp [Method.restored,Nat.ne_of_gt lt]
  refine ⟨⟨h.scopes,one,?_⟩,rfl,by simp [Method.restored,size];omega,?_,?_,?_⟩
  · rw [h.same _ (by rw [sz];omega) outside]
    cases arg <;> cases one <;> simp [Method.body,Memory.enter,Method.frame,Method.Arg.attach]
  · intro j dead
    have lt := (Array.getElem?_eq_some_iff.mp dead).choose
    exact (old _ lt).trans (h.dead _ ((Method.prior lt).trans dead))
  · intro j lt nw
    exact (old _ lt).trans ((h.same _ (by rw [sz];omega) nw).trans (Method.prior lt))
  · intro j lo hi no
    simp only [Method.restored,Array.size_setIfInBounds] at hi
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · subst j; simp [Method.restored,show m.blocks.size < out.blocks.size by omega]
    · simp only [Method.restored,Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt lt)]
      exact h.holes j (by rw [sz];omega) hi no

end Added

end Theseus.Library

namespace Theseus.Library.Dynamic.Rollback
def errorBlock (z : Int) : Block :=
  {storage := .exception, ty := some .int, size := 1, fill := .uninit,
   cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num z)}

end Theseus.Library.Dynamic.Rollback

namespace Theseus.Library.Catch
def object (j : Nat) : ExceptionObject := ⟨.int,.loc ⟨j,0⟩⟩
end Theseus.Library.Catch

namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
variable {q : State}
theorem State.Borrow.push {i : Nat} {y : Item} (view : q.Borrow i y) (x : Item) :
    (q.push x).Borrow i y := by
  unfold Borrow State.push
  rw [List.getElem?_append_left view.within]
  exact view

namespace Append

def nextBudget (b : Budget) := (b.spend .allocation).spend .copy
def nextItem (m : Memory) (src : Item) : Item := ⟨m.blocks.size+2,src.value⟩

abbrev SourceView := Memory → Plan → Item → Prop

def Input (borrow : SourceView) (m : Memory) (s : Site) (q : State) (src : Item) :=
  (∃ i, q.Borrow i src) ∨
    (borrow m q.plan src ∧ Fits src.value ∧ ∀ j, src.owns j → ¬q.touches s j)

end Append
end Theseus.Library.Mini

/-! Each completed copy consumes an allocation charge followed by a copy
charge. The first refusal determines the error code and the number of
private slots consumed before the exception is allocated. -/
namespace Theseus.Library.Mini.Copy

inductive Passed : Budget → Nat → Budget → Prop
  | nil (b : Budget) : Passed b 0 b
  | step {b c : Budget} {n : Nat} : b.allocations ≠ 0 → b.copies ≠ 0 →
      Passed (Append.nextBudget b) n c → Passed b (n+1) c

inductive Refused (b : Budget) : Nat → Int → Budget → Prop
  | allocation : b.allocations = 0 → Refused b 2 71 b
  | copy : b.allocations ≠ 0 → b.copies = 0 → Refused b 7 72 (b.spend .allocation)

variable {n : Nat} {b c : Budget}

theorem Passed.snoc (h : Passed b n c) (a : c.allocations ≠ 0) (x : c.copies ≠ 0) :
    Passed b (n+1) (Append.nextBudget c) := by
  induction h with
  | nil => exact .step a x (.nil _)
  | step ha hx _ ih => exact .step ha hx (ih a x)

end Theseus.Library.Mini.Copy

namespace Theseus.Library.Mini.Tracked
def make (s t : String) (fn : String) (args : List Expr) :=
  Expr.newObj ⟨ptrTy,.prvalue,s⟩ none
    (some (.construct ⟨trackedTy,.prvalue,t⟩ fn args))

end Theseus.Library.Mini.Tracked

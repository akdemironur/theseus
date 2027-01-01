import M07Progress

/-! The named automatic object reserves its destination before evaluating
the plan reference. The caller retains all storage from before reservation.
A successful declaration registers destruction in the enclosing scope. -/
namespace Theseus.Library.Mini

structure Fresh where
  bs : Array (Option Block)
  id : String
  sc : Scope
  rest : List Scope

namespace Fresh
variable (f : Fresh)

def before : Memory := ⟨f.bs,f.sc :: f.rest⟩
def site : Site := ⟨f.id,f.bs.size⟩
def named : Scope :=
  {f.sc with names := (f.id,f.site.loc) :: f.sc.names, owned := f.bs.size :: f.sc.owned}
def reserved : Block :=
  {storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅
   phase := .reserved, localDecl := some f.id}
def destination : Memory := ⟨f.bs.push (some f.reserved),f.named :: f.rest⟩
def scheduled := Memory.schedule f.named f.site.loc dtorName
def binding : Param := ⟨f.id,ty,false⟩
end Fresh

structure Created (f : Fresh) (out : Memory) : Prop where
  scopes : out.scopes = f.scheduled :: f.rest
  runtime : out.constantFloor = none
  size : out.blocks.size = f.bs.size + 6
  retired : out.blocks[f.bs.size+5]? = some none
  other : ∀ j : Nat, j < f.bs.size → out.blocks[j]? = f.bs[j]?

end Theseus.Library.Mini

/-! A temporary vector for copy or move growth. Its capacity is positive.
The ninth new slot is either a live table or the integer exception. Only
successful construction schedules the vector destructor. -/
namespace Theseus.Library.Mini

structure Growth where
  f : Fresh
  r : Plan
  cap : Nat

namespace Growth
open Logic Theseus.Library.Dynamic Dynamic.Rollback

variable (g : Growth)

def stmt (i : Info) (ref bound : Expr) :=
  Stmt.seq [.decl g.f.binding (.construct i tableCtorName [ref,bound])]

def table := g.f.bs.size+8
def state : State := ⟨g.r,g.table,[],g.cap⟩
def ex := Catch.object g.table

def failed (g : Growth) := install (Method.padded g.f.before 8) (errorBlock 71)
def retired (g : Growth) := {g.failed with scopes := g.f.named :: g.f.rest}

def exception (g : Growth) :=
  install (Method.padded (⟨g.f.bs,g.f.rest⟩ : Memory) 8) (errorBlock 71)

structure Created (out : Memory) : Prop where
  scopes : out.scopes = g.f.scheduled :: g.f.rest
  runtime : out.constantFloor = none
  size : out.blocks.size = g.f.bs.size+9
  retired : ∀ j, g.f.bs.size+5 ≤ j → j < g.table → out.blocks[j]? = some none
  other : ∀ j, j < g.f.bs.size → ¬g.r.owns j → out.blocks[j]? = g.f.bs[j]?

theorem Created.lookup {g : Growth} {out : Memory} (h : g.Created out) :
    out.lookup g.f.id = .ok (.loc g.f.site.loc) := by
  simp [Memory.lookup,h.scopes,Fresh.scheduled,Memory.schedule,Fresh.named,List.lookup]
  rfl

end Growth
end Theseus.Library.Mini

/-! Each constructor starts with four reserved member blocks. The k-th
stage has initialized the first k members. The concrete values are
parameters, for shared use by empty, move and growth construction. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

inductive Column where
  | plan | data | count | capacity

namespace Column

def number : Column → Nat
  | .plan => 1
  | .data => 2
  | .count => 3
  | .capacity => 4

def offset : Column → Nat
  | .plan => 0
  | .data => 8
  | .count => 16
  | .capacity => 20

def field : Column → Param
  | .plan => Source.plan
  | .data => Source.data
  | .count => Source.count
  | .capacity => Source.capacity

def addr (c : Column) (s : Site) : Addr := ⟨s.root + c.number,0⟩

def value (q : State) : Column → Value
  | .plan => .ptr q.plan.loc
  | .data => .ptr q.ptr
  | .count => .num q.size
  | .capacity => .num q.cap

def pending (c : Column) (s : Site) : Block :=
  {storage := .member, phase := .reserved, ty := some c.field.ty, size := 1
   fill := .uninit, cells := ∅, position := some (s.root,c.offset)}

def image (c : Column) (s : Site) (q : State) :=
  OneField.member s.root c.offset c.field.ty (value q c)

def stage (c : Column) (s : Site) (q : State) (k : Nat) : Block :=
  if c.number ≤ k then c.image s q else c.pending s

theorem nz (c : Column) (s : Site) : (c.addr s).block ≠ 0 := by
  cases c <;> simp [addr,number]

theorem typed (c : Column) (q : State) : Shape c.field.ty (value q c) := by
  cases c <;> trivial

end Column

namespace Fresh

variable (f : Fresh) (q : State)

def objects (phase : Phase) (k : Nat) : Object.StorageMap :=
  ((((f.bs.push (some (f.site.header phase))).push (some (Column.plan.stage f.site q k))).push
    (some (Column.data.stage f.site q k))).push (some (Column.count.stage f.site q k))).push
    (some (Column.capacity.stage f.site q k))

def stage (k : Nat) : Memory := ⟨f.objects q .constructing k,f.named :: f.rest⟩
def started : Memory :=
  let bs := f.bs.push (some (f.site.header .constructing))
  ⟨(((bs.push (some (Column.plan.pending f.site))).push (some (Column.data.pending f.site))).push
     (some (Column.count.pending f.site))).push (some (Column.capacity.pending f.site)),
    f.named :: f.rest⟩
def after : Memory := ⟨(f.objects q .live 4).push none,f.scheduled :: f.rest⟩

theorem stage_zero : f.stage q 0 = f.started := rfl

theorem size (k : Nat) : (f.stage q k).blocks.size = f.bs.size + 5 := by
  simp [stage,objects]

theorem prior (k : Nat) (j : Nat) (lt : j < f.bs.size) : (f.stage q k).blocks[j]? = f.bs[j]? := by
  slot_lookup [stage,objects]

theorem created (runtime : f.before.constantFloor = none) : Created f (f.after q) := by
  refine ⟨rfl,runtime,by simp [after,objects],?_,?_⟩
  · simp only [after,objects,Array.getElem?_push,Array.size_push]
    rfl
  · intro j lt
    slot_lookup [after,objects]

theorem root (k : Nat) (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    Method.Direct (f.stage q k) f.site.loc (f.site.header .constructing) cls := by
  refine ⟨nz,?_,Nat.zero_lt_one,rfl,.inr (.inr rfl),rfl,rfl,rfl,rt⟩
  slot_lookup [stage,objects,site,Site.loc]

theorem prior_plan {r : Plan} (h : PlanLayout f.before r) (k : Nat) :
    PlanLayout (f.stage q k) r :=
  h.transport (fun j _ lt => f.prior q k j lt) h.direct.runtime

theorem reserve (budget : f.bs.size + 6 ≤ 2^31) :
    f.before.reserveLocal f.binding = .ok (f.destination,f.site.loc) := by
  have limit : ¬ f.before.blocks.size ≥ 2^31 := by change ¬ f.bs.size ≥ 2^31; omega
  simp [Memory.reserveLocal,binding,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

end Fresh
end Theseus.Library.Mini

/-! Resolve the automatic class destination and reserve each member, in
declaration order, using the machine's record layout computation. -/
namespace Theseus.Library.Mini.Fresh
open Logic Logic.Indexed

variable {f : Fresh} {p : Program}

private theorem reserve_member {m : Memory} (u : Column) {bytes : Nat}
    (size : m.blocks.size = f.bs.size + u.number) (budget : f.bs.size + 6 ≤ 2^31) :
    m.reserveMember u.field.ty (f.bs.size,u.offset) bytes false =
      .ok (⟨m.blocks.push (some (u.pending f.site)),m.scopes⟩,u.addr f.site) := by
  have upper : u.number ≤ 4 := by cases u <;> decide
  have limit : ¬ m.blocks.size ≥ 2^31 := by omega
  cases u <;> simp [Column.field,Source.plan,Source.data,Source.count,Source.capacity,tableTy,
    Memory.reserveMember,Memory.reserve,limit] <;> rw [size] <;> rfl

set_option maxHeartbeats 650000 in
theorem beginRecord (link : p = App.program) (nz : f.bs.size ≠ 0) (budget : f.bs.size + 6 ≤ 2^31) :
    f.destination.beginRecord Source.record.fields (some ty) p.records none none false
      (some f.site.loc) = .ok (f.started,.loc f.site.loc) := by
  have elem : f.destination.element f.site.loc = .ok f.reserved := by
    simp [Memory.element,Memory.storageAt,destination,Site.loc,site,nz,reserved]
  have storage : f.destination.storageAt f.site.loc = .ok f.reserved := by
    simp [Memory.storageAt,destination,Site.loc,site,nz]
  have held : f.destination.retainedMember? (some f.site.loc) = none := by
    simp [Memory.retainedMember?,Site.loc,site,destination,reserved]
  rw [Memory.beginRecord,held]
  have layout : Memory.layout p.records (p.records.length+1) Source.record.fields =
      .ok ⟨24,8,[(0,8),(8,8),(16,4),(20,4)]⟩ := by subst p; apply layout_eq; decide +kernel
  simp only [Memory.record,show f.destination.scopes = f.named :: f.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,elem,storage,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  have dest : (f.site.loc.index == 0 && f.reserved.phase == Phase.reserved &&
      f.reserved.ty == some ty && (f.reserved.storage == Storage.member ||
      f.named.owned.contains f.site.loc.block)) = true := by
    change (true && (f.bs.size :: f.sc.owned).contains f.bs.size) = true
    simp
  rw [ite_eq_left dest]
  let add := fun (m : Memory) (u : Column) => Memory.mk (m.blocks.push (some (u.pending f.site))) m.scopes
  let first := add f.destination .plan
  let second := add first .data
  let third := add second .count
  have plan : f.destination.reserveMember (.ptr planTy) (f.bs.size,0) 8 false =
      .ok (first,Column.plan.addr f.site) :=
    reserve_member .plan (by simp [destination,Column.number]) budget
  have data : first.reserveMember tableTy (f.bs.size,8) 8 false =
      .ok (second,Column.data.addr f.site) :=
    reserve_member .data (by simp [first,add,destination,Column.number]) budget
  have count : second.reserveMember .int (f.bs.size,16) 4 false =
      .ok (third,Column.count.addr f.site) :=
    reserve_member .count (by simp [second,first,add,destination,Column.number]) budget
  have capacity : third.reserveMember .int (f.bs.size,20) 4 false =
      .ok (add third .capacity,Column.capacity.addr f.site) :=
    reserve_member .capacity (by simp [third,second,first,add,destination,Column.number]) budget
  simp only [Source.record,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.site.loc.block = f.bs.size by rfl,
    Source.plan,Source.data,Source.count,Source.capacity,plan,data,count,capacity,
    show Memory.isBaseSlot ⟨"field:MiniVector/plan",.ptr planTy,false⟩ = false by decide +kernel,
    show Memory.isBaseSlot ⟨"field:MiniVector/data",tableTy,false⟩ = false by decide +kernel,
    show Memory.isBaseSlot ⟨"field:MiniVector/n",.int,false⟩ = false by decide +kernel,
    show Memory.isBaseSlot ⟨"field:MiniVector/cap",.int,false⟩ = false by decide +kernel,Bool.false_eq_true,↓reduceIte]
  simp [third,second,first,add,destination,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

end Theseus.Library.Mini.Fresh

/-! Initializing a member consumes exactly its reserved destination.
The source is a by-reference argument and survives the private frame. -/
namespace Theseus.Library.Mini.Fresh
open Logic Logic.Indexed

variable {f : Fresh} {q : State} {id name : String} {a : Addr} {p : Program} {r : Plan}

abbrev frame (f : Fresh) (id name : String) (a : Addr) (q : State) (k : Nat) :=
  Method.frame cls f.site.loc (.record id name a) (f.stage q k)

theorem receiver (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none)
    (distinct : id ≠ "this") (k : Nat) :
    fieldOwner (f.frame id name a q k) none = .ok (.loc f.site.loc) := by
  let m := f.frame id name a q k
  let d : Addr := ⟨(f.stage q k).blocks.size,0⟩
  have lookup : m.lookup "this" = .ok (.loc d) := by
    simp [m,Method.frame,Method.scope,Method.Arg.names,Memory.lookup,List.lookup,
      beq_eq_false_iff_ne.mpr (Ne.symm distinct)]
    rfl
  have present : m.blocks[d.block]? = some (some (Method.self cls f.site.loc)) := by
    simp [m,Method.frame,Method.Arg.attach,d]
  have load : m.load (.loc d) = .ok (.ptr f.site.loc) := by
    have pos : d.block ≠ 0 := by simp [d,size]
    simp only [Memory.load,Memory.element,Memory.storageAt,pos,present,↓reduceIte]
    rfl
  have root : m.element f.site.loc = .ok (f.site.header .constructing) :=
    ((f.root q k nz rt).inside (arg := .record id name a)).element
  change fieldOwner m none = _
  simp only [fieldOwner,lookup,load,Memory.deref,root,Bind.bind,Except.bind]
  rfl

private theorem pending (u : Column) :
    (f.frame id name a q (u.number-1)).element (u.addr f.site) = .ok (u.pending f.site) := by
  have pres : (f.frame id name a q (u.number-1)).blocks[(u.addr f.site).block]? =
      some (some (u.pending f.site)) := by
    cases u <;> simp only [frame,Method.frame,Method.Arg.attach,stage,objects,Column.addr,Column.number,
      site,Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,pres,u.nz,↓reduceIte]
  rfl

private theorem install (u : Column) :
    (f.frame id name a q (u.number-1)).initScalar (u.addr f.site) (u.value q) =
      .ok (f.frame id name a q u.number) := by
  simp only [Memory.initScalar,pending,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have ok : (u.addr f.site).index = 0 ∧ (u.pending f.site).size = 1 ∧
      (u.pending f.site).phase = .reserved ∧ (u.pending f.site).scalarPrefix = none :=
    ⟨rfl,rfl,rfl,rfl⟩
  rw [ite_eq_left ok]
  cases u <;> simp (disch := omega) [frame,Method.frame,Method.Arg.attach,stage,objects,
    Column.addr,Column.number,site,Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl

theorem write (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) (u : Column) :
    (f.frame id name a q (u.number-1)).initField (.loc f.site.loc) u.field (u.value q) =
      .ok (f.frame id name a q u.number) := by
  have elem : (f.frame id name a q (u.number-1)).element f.site.loc =
      .ok (f.site.header .constructing) :=
    ((f.root q _ nz rt).inside (arg := .record id name a)).element
  have select : (f.frame id name a q (u.number-1)).member (.loc f.site.loc) u.field.id =
      .ok (.loc (u.addr f.site)) := by
    simp only [Memory.member,Memory.recordAt,elem,Bind.bind,Except.bind]
    cases u <;> rfl
  have commit := install (id := id) (name := name) (a := a) (f := f) (q := q) u
  cases u <;> simp only [Memory.initField,select,commit,Bind.bind,Except.bind] <;> rfl

end Theseus.Library.Mini.Fresh

/-! Publication marks a fully initialized automatic vector live and
adds its destructor to the enclosing scope. A zero-capacity object
contains no dynamic allocation and preserves the entire old heap. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m : Memory} {r : Plan} {f : Fresh} {j : Nat}

theorem PlanLayout.bound (h : PlanLayout m r) (mem : r.owns j) : j < m.blocks.size := by
  obtain ⟨_,hb⟩ := h.destroyed
  have hi : r.root + 3 < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).choose
  exact Nat.lt_of_le_of_lt mem.2 hi

namespace Fresh
variable (f : Fresh) (q : State)

theorem publish :
    (Method.padded (f.stage q 4) 1).onExit dtorName (.loc f.site.loc) = f.after q := by
  have present : (Method.padded (f.stage q 4) 1).blocks[f.site.loc.block]? =
      some (some (f.site.header .constructing)) := by
    slot_lookup [Method.padded,Object.holes,stage,objects,site,Site.loc]
  simp only [Memory.onExit,Memory.markLive,present,
    show (Method.padded (f.stage q 4) 1).scopes = f.named :: f.rest from rfl]
  change Memory.mk ((Method.padded (f.stage q 4) 1).blocks.setIfInBounds f.bs.size
    (some (f.site.header .live))) (f.scheduled :: f.rest) = _
  simp [Method.padded,Object.holes,stage,objects,after,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem after_root :
    (f.after q).blocks[f.site.root]? = some (some (f.site.header .live)) := by
  slot_lookup [after,objects,site]

theorem after_field (u : Column) :
    (f.after q).blocks[(u.addr f.site).block]? = some (some (u.image f.site q)) := by
  cases u <;> simp only [after,objects,site,Column.addr,Column.number,Array.getElem?_push,Array.size_push]
  all_goals repeat' first | rfl | omega | split

theorem after_vector (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    VectorAt (f.after q) f.site q := by
  have field (u : Column) :
      Slot (f.after q) (u.addr f.site) (u.image f.site q) 0 u.field.ty .live (u.value q) :=
    ⟨u.nz _,f.after_field q u,Nat.zero_lt_one,rfl,rfl,rfl,rfl,u.typed _,rt⟩
  exact ⟨⟨⟨nz,f.after_root q,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩,
    ⟨_,(field .plan).present⟩,⟨_,(field .data).present⟩,⟨_,(field .count).present⟩,
    ⟨_,(field .capacity).present⟩⟩,field .plan,field .data,field .count,field .capacity⟩

variable {f}

theorem ready (h : PlanLayout f.before r) :
    Ready (f.after (State.empty r)) f.site (State.empty r) := by
  let q := State.empty r
  have hi : r.loc.block < f.bs.size := (Array.getElem?_eq_some_iff.mp h.direct.present).choose
  have v := f.after_vector q (by omega) h.direct.runtime
  have created := f.created q h.direct.runtime
  have plan := h.transport (fun j _ => created.other j) created.runtime
  refine ⟨⟨v.layout,plan,by simp [State.empty],fun _ => rfl,
    fun ne => False.elim (ne rfl),State.empty_legal _,?_,?_⟩,v,.zero,by simp [State.empty]⟩
  · intro j owned shared
    have lo : f.bs.size ≤ j := by
      simp only [State.owns,State.dynamic,State.empty,ne_eq,not_true_eq_false,false_and,
        inside,List.not_mem_nil,exists_false,or_self,or_false] at owned
      exact owned.1
    exact (Nat.not_lt_of_ge lo) (h.bound shared)
  · simp [State.empty,State.dynamic,inside]

end Fresh
end Theseus.Library.Mini

namespace Theseus.Library.Mini.Fresh
open Logic Logic.Indexed

variable {p : Program} {f : Fresh} {r : Plan} {q : State} {i : Info} {k : Code}
  {vs : Stack} {fn id name : String} {arg : Expr} {a : Addr} {code : Stmt}

def next (f : Fresh) (i : Info) (k : Code) : Code :=
  .register dtorName (.loc f.site.loc) :: .initLocal i f.binding f.site.loc :: k

def tail (f : Fresh) (i : Info) (fn : String) (k : Code) : Code :=
  .endCall fn .void :: .barrier :: .drop :: f.next i k

end Theseus.Library.Mini.Fresh

/-! Entry of the checked growth constructor. Both argument orders share
one destination and bind the plan by reference and capacity by value. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed

variable {p : Program} {g : Growth} {k : Code} {vs : Stack} {i : Info}
  {b : Budget} {ref bound : Expr}

def initial (g : Growth) : State := ⟨g.r,0,[],g.cap⟩
def stage (g : Growth) (j : Nat) := g.f.stage g.initial j
def self (g : Growth) : Addr := ⟨g.f.bs.size+5,0⟩
def arg (g : Growth) : Addr := ⟨g.f.bs.size+6,0⟩
def scope (g : Growth) : Scope :=
  {names := [("d6",g.arg),("d5",g.r.loc),("this",g.self)]
   owned := [g.arg.block,g.self.block]}
def frame (g : Growth) (j : Nat) : Memory :=
  let m := g.stage j
  ⟨(m.blocks.push (some (Method.self cls g.f.site.loc))).push
    (some (Method.param .int (.num g.cap))),g.scope :: m.scopes⟩
def endCtor (g : Growth) (i : Info) (k : Code) :=
  Instr.endCall tableCtorName .void :: .drop :: g.f.next i k

theorem nonzero (plan : PlanAt g.f.before g.r b) : g.f.bs.size ≠ 0 := by
  have lt : g.r.root < g.f.bs.size := (Array.getElem?_eq_some_iff.mp plan.layout.direct.present).choose
  omega

@[simp] theorem size (g : Growth) (j : Nat) :
    (g.frame j).blocks.size = g.f.bs.size+7 := by simp [frame,stage,Fresh.size]

theorem prior {j a : Nat} (lt : a < g.f.bs.size+5) :
    (g.frame j).blocks[a]? = (g.stage j).blocks[a]? := by
  slot_lookup [frame,stage,Fresh.size]

theorem earlier (g : Growth) (j a : Nat) (lt : a < g.f.bs.size) :
    (g.frame j).blocks[a]? = g.f.bs[a]? :=
  (prior (by omega)).trans (g.f.prior _ _ _ lt)

theorem root (plan : PlanAt g.f.before g.r b) (j : Nat) :
    Method.Direct (g.frame j) g.f.site.loc (g.f.site.header .constructing) cls :=
  (g.f.root g.initial j (nonzero plan) plan.destroyed.runtime).transport
    (prior (by simp [Fresh.site,Site.loc])) plan.destroyed.runtime

theorem entry (link : p = App.program) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+7 ≤ 2^31) :
    enterFunction p tableCtorName [.ptr g.f.site.loc,.loc g.r.loc,.num g.cap]
        (.drop :: g.f.next i k) vs g.f.started =
      .ok (.live (.exec Source.tableCtor.body :: g.endCtor i k) vs (g.frame 0)) := by
  have rt := plan.destroyed.runtime
  have obj := g.f.root g.initial 0 (nonzero plan) rt
  have runtime : g.f.started.inConstant = false := by
    have ok : g.f.started.constantFloor = none := rt
    simp [Memory.inConstant,ok]
  let one := Method.frame cls g.f.site.loc .none g.f.started
  let two := Method.frame cls g.f.site.loc (.record "d5" planCls g.r.loc) g.f.started
  have count : g.f.started.blocks.size = g.f.bs.size+5 := g.f.size g.initial 0
  have first : bindParam g.f.started.enter ⟨"this",.ptr ty,false⟩ (.ptr g.f.site.loc) =
      .ok one := by
    have small : ¬ g.f.started.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,Memory.enter,small,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
    rfl
  have old := g.f.prior_plan g.initial plan.layout 0
  have dest : one.element g.r.loc = .ok (g.r.header .live) :=
    (old.direct.transport (out := one) (Method.prior (cls := cls) (a := g.f.site.loc)
      (arg := .none) (Array.getElem?_eq_some_iff.mp old.direct.present).choose) rt).element
  have second : bindParam one ⟨"d5",planTy,true⟩ (.loc g.r.loc) = .ok two := by
    simp [bindParam,Memory.bind,dest,Bind.bind,Except.bind]
    rfl
  have third : bindParam two ⟨"d6",.int,false⟩ (.num g.cap) = .ok (g.frame 0) := by
    have room' : two.blocks.size = g.f.started.blocks.size+1 := by
      simp [two,Method.frame,Method.Arg.attach]
    have small : ¬ two.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,small,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [room']
    simp only [two,Method.frame,Method.scope,Method.Arg.names,Method.Arg.attach,count]
    rfl
  have name : g.f.started.recordName (.ptr g.f.site.loc) = .ok cls := obj.recordName
  simp [enterFunction,Source.table_def link,Source.tableCtor,Source.receiver,runtime,name,
    List.foldlM,first,second,third,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem launch (link : p = App.program) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+7 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live (.exec Source.tableCtor.body :: g.endCtor i k) vs (g.frame 0)) := by
  have obj := g.f.root g.initial 0 (nonzero plan) plan.destroyed.runtime
  have body : constructorBody p i tableCtorName Source.record (.loc g.f.site.loc)
      [.loc g.r.loc,.num g.cap] vs (g.f.next i k) g.f.started =
      .ok (.live (.exec Source.tableCtor.body :: g.endCtor i k) vs (g.frame 0)) := by
    change (g.f.started.address (.loc g.f.site.loc)).bind (fun ptr =>
      enterFunction p tableCtorName [ptr,.loc g.r.loc,.num g.cap] (.drop :: g.f.next i k)
        vs g.f.started) = _
    have address : g.f.started.address (.loc g.f.site.loc) = .ok (.ptr g.f.site.loc) := obj.address
    rw [address]
    exact entry link plan room
  refine (RecordLocal.beginCtor (id := g.f.id) (cls := cls) (g.f.reserve (by omega))).trans ?_
  refine Initializer.two reference count ?_
  intro order args hd
  change constructObject p i tableCtorName order (.initLocal i g.f.binding g.f.site.loc :: k)
    args g.f.destination false = _
  unfold constructObject
  rw [type]
  unfold ty
  simp only [Source.record_def link,hd]
  change checked i ((g.f.destination.beginRecord Source.record.fields (some ty) p.records none
    none false (some g.f.site.loc)).bind (fun result => constructorBody p i tableCtorName Source.record
      result.2 [.loc g.r.loc,.num g.cap] vs (.register dtorName result.2 ::
        .initLocal i g.f.binding g.f.site.loc :: k) result.1)) = _
  rw [Fresh.beginRecord link (nonzero plan) (by omega)]
  exact congrArg (checked i) body

end Theseus.Library.Mini.Growth

/-! The private constructor initializes null data and a positive capacity
before the allocation hook. This is a constructing record, not yet a
usable vector or a destination for a vector destructor. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed

variable {p : Program} {g : Growth} {k : Code} {vs : Stack} {i : Info}
  {b : Budget} {m : Memory}

abbrev inside (g : Growth) := (g.frame 4).enter

theorem init (u : Column) (plan : PlanAt g.f.before g.r b) :
    (g.frame (u.number-1)).initField (.loc g.f.site.loc) u.field (u.value g.initial) =
      .ok (g.frame u.number) := by
  let m := g.frame (u.number-1)
  have elem : m.element g.f.site.loc = .ok (g.f.site.header .constructing) :=
    (root plan _).element
  have select : m.member (.loc g.f.site.loc) u.field.id = .ok (.loc (u.addr g.f.site)) := by
    simp only [Memory.member,Memory.recordAt,elem,Bind.bind,Except.bind]
    cases u <;> rfl
  have pres : m.blocks[(u.addr g.f.site).block]? = some (some (u.pending g.f.site)) := by
    cases u <;> simp only [m,frame,stage,Fresh.stage,Fresh.objects,Column.addr,Column.number,
      Fresh.site,Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  have pending : m.element (u.addr g.f.site) = .ok (u.pending g.f.site) := by
    simp only [Memory.element,Memory.storageAt,pres,u.nz,↓reduceIte]
    rfl
  have put : m.initScalar (u.addr g.f.site) (u.value g.initial) = .ok (g.frame u.number) := by
    simp only [Memory.initScalar,pending,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : (u.addr g.f.site).index = 0 ∧ (u.pending g.f.site).size = 1 ∧
        (u.pending g.f.site).phase = .reserved ∧ (u.pending g.f.site).scalarPrefix = none :=
      ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    cases u <;> simp (disch := omega) [m,frame,stage,Fresh.stage,Fresh.objects,
      Column.addr,Column.number,Fresh.site,Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl
  change m.initField _ _ _ = _
  cases u <;> simp only [Memory.initField,select,put,Bind.bind,Except.bind] <;> rfl

theorem receiver (g : Growth) (j : Nat) :
    (g.frame j).blocks[g.self.block]? = some (some (Method.self cls g.f.site.loc)) := by
  slot_lookup [frame,self,stage,Fresh.size]

theorem capacity (g : Growth) (j : Nat) :
    (g.frame j).blocks[g.arg.block]? = some (some (Method.param .int (.num g.cap))) := by
  slot_lookup [frame,arg,stage,Fresh.size]

theorem loadReceiver (present : m.blocks[g.self.block]? = some (some (Method.self cls g.f.site.loc))) :
    m.load (.loc g.self) = .ok (.ptr g.f.site.loc) := by
  have nz : g.self.block ≠ 0 := by simp [self]
  simp only [Memory.load,Memory.element,Memory.storageAt,nz,present,↓reduceIte]
  rfl

theorem readCapacity (pos : String) (name : m.lookup "d6" = .ok (.loc g.arg))
    (present : m.blocks[g.arg.block]? = some (some (Method.param .int (.num g.cap))))
    (rt : m.constantFloor = none) :
    Eval p (Source.readVar pos "d6") m (.num g.cap) m := by
  have slot : Slot m g.arg (Method.param .int (.num g.cap)) 0 .int .live (.num g.cap) :=
    ⟨by simp [arg],present,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
  exact eval_read (Eval.var name) slot (by intro bad; cases bad)

theorem owner (plan : PlanAt g.f.before g.r b) (j : Nat) :
    fieldOwner (g.frame j) none = .ok (.loc g.f.site.loc) := by
  have look : (g.frame j).lookup "this" = .ok (.loc g.self) := rfl
  simp only [fieldOwner,look,loadReceiver (receiver _ j),Memory.deref,
    (root plan j).element,Bind.bind,Except.bind]
  rfl

theorem fields (plan : PlanAt g.f.before g.r b) :
    To p (.live (.exec Source.tableCtor.body :: k) vs (g.frame 0))
      (.live (Source.tableBody.map Instr.exec ++ .leave :: k) vs g.inside) := by
  have rt := plan.destroyed.runtime
  have name : (g.frame 0).lookup "d5" = .ok (.loc g.r.loc) := rfl
  have original : PlanAt (g.frame 0) g.r b :=
    plan.transport (fun j _ lt => g.earlier 0 j lt) rt
  have alloc : Exec p (.fieldInit Source.plan
      (Source.addr "52:43" planTy (Source.variableAt "52:44" "d5" planTy)))
      (g.frame 0) (g.frame 1) :=
    Initializer.scalar (Object.addressOf (Eval.var name) original.layout.direct.address)
      rfl (fun _ _ => rfl) (owner plan 0) (init .plan plan)
  have data : Exec p (.fieldInit Source.data (Source.null "52:53" tableTy))
      (g.frame 1) (g.frame 2) :=
    Initializer.scalar (Eval.cast Eval.lit (by decide) rfl) rfl (fun _ _ => rfl)
      (owner plan 1) (init .data plan)
  have count : Exec p (.fieldInit Source.count (.lit (Source.info "52:65") 0))
      (g.frame 2) (g.frame 3) :=
    Initializer.scalar Eval.lit rfl (fun _ _ => rfl) (owner plan 2) (init .count plan)
  have cap : Exec p (.fieldInit Source.capacity (Source.readVar "52:73" "d6"))
      (g.frame 3) (g.frame 4) :=
    Initializer.scalar (readCapacity _ rfl (g.capacity 3) rt) rfl (fun _ _ => rfl)
      (owner plan 3) (init .capacity plan)
  exact Arguments.seq.trans ((alloc _ _).trans ((data _ _).trans ((count _ _).trans
    ((cap _ _).trans Arguments.block))))

theorem active (plan : PlanAt g.f.before g.r b) :
    VectorAt g.inside g.f.site g.initial .constructing := by
  have slot (u : Column) : Slot g.inside (u.addr g.f.site) (u.image g.f.site g.initial) 0
      u.field.ty .live (u.value g.initial) := by
    refine ⟨u.nz _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,u.typed _,plan.destroyed.runtime⟩
    cases u <;> simp only [inside,Memory.enter,frame,stage,Fresh.stage,Fresh.objects,Column.addr,
      Column.number,Fresh.site,Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  have direct := (root plan 4).transport (out := g.inside) rfl plan.destroyed.runtime
  exact ⟨⟨direct,⟨_,(slot .plan).present⟩,⟨_,(slot .data).present⟩,
    ⟨_,(slot .count).present⟩,⟨_,(slot .capacity).present⟩⟩,
    slot .plan,slot .data,slot .count,slot .capacity⟩

end Theseus.Library.Mini.Growth

/-! The actual allocation hook follows member initialization and precedes
table allocation. At zero, it exits with a live integer exception. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {p : Program} {g : Growth} {k : Code} {vs : Stack} {i : Info}
  {b : Budget} {ref bound : Expr}

def assign := Stmt.eval (.binary (Source.info "54:5" tableTy .lvalue) "="
  (Source.field "54:5" Source.data) Source.newSlots)
def tail (g : Growth) (i : Info) (k : Code) :=
  Instr.drop :: .exec assign :: .leave :: g.endCtor i k

def charged (g : Growth) (b : Budget) :=
  Method.padded (Charge.allocation.updated g.inside g.r b) 1
def aborted (g : Growth) := install (Method.padded g.inside 1) (errorBlock 71)

@[simp] theorem inside_size (g : Growth) : g.inside.blocks.size = g.f.bs.size+7 :=
  g.size 4

theorem insidePlan (plan : PlanAt g.f.before g.r b) : PlanAt g.inside g.r b :=
  plan.transport (fun j _ lt => g.earlier 4 j lt) plan.destroyed.runtime

theorem dispatch (plan : PlanAt g.f.before g.r b) (ordinary : Object.Ordinary k) :
    dispatchPhase g.inside (.loc g.r.loc) (g.tail i k) = .loc g.r.loc := by
  have lt : g.r.root < g.f.bs.size :=
    (Array.getElem?_eq_some_iff.mp plan.layout.direct.present).choose
  have ne : (Value.loc g.f.site.loc == .loc g.r.loc) = false := by
    change (g.f.bs.size == g.r.root && true) = false
    simp [Nat.ne_of_gt lt]
  have obj := (active plan).layout.direct
  have recv : g.inside.receiver (.loc g.f.site.loc) =
      .ok (g.f.site.loc,g.f.site.header .constructing) := obj.recordAt
  have whole : g.inside.mostDerived (.loc g.f.site.loc) = .ok (.loc g.f.site.loc) := by
    simp only [Memory.mostDerived,recv,obj.derived,Option.getD_none,obj.element,Bind.bind,Except.bind]
    rfl
  simp only [dispatchPhase,tail,endCtor,Fresh.next,List.findSome?,whole,Except.toOption,ne,
    Bind.bind,Option.bind]
  exact ordinary _ _

theorem paid (plan : PlanAt g.f.before g.r b) :
    PlanAt (g.charged b) g.r (b.spend .allocation) ∧ Changes g.inside (g.charged b) 1 g.r.owns := by
  obtain ⟨updated,step⟩ := Charge.update .allocation (insidePlan plan)
  exact ⟨updated.padded,step.trans (Changes.holes _ 1 _)⟩

theorem check (link : p = App.program) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+7 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live (.invoke (Source.info "53:5" .void) allocationName [0] :: g.tail i k)
        (.ptr g.r.loc :: vs) g.inside) := by
  refine (launch link plan room type reference count).trans ((fields plan).trans ?_)
  let recv := Source.addr "53:5" planTy
    (Source.deref "53:5" planTy (Source.load "53:5" Source.plan))
  refine To.step (u := .live (.eval (.call (Source.info "53:5" .void) allocationName [recv]) ::
    g.tail i k) vs g.inside) rfl rfl ?_
  have obj : Inside g.inside g.f.site g.initial .constructing :=
    ⟨active plan,g.self,rfl,loadReceiver (g.receiver 4)⟩
  have current := (insidePlan plan).layout.direct
  have call : Eval p recv g.inside (.ptr g.r.loc) g.inside :=
    Object.addressOf (Eval.dereference (obj.loadPlan _) current.designate) current.address
  exact Arguments.call1.trans (call _ _)

theorem charge (link : p = App.program) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+9 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination)
    (ordinary : Object.Ordinary k) (legal : b.Legal) (ok : b.allocations ≠ 0) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live (.exec assign :: .leave :: g.endCtor i k) vs (g.charged b)) := by
  refine (check link plan (by omega) type reference count).trans ?_
  refine (Charge.success .allocation (order := [0]) (vs := vs) (k := g.tail i k)
    (stack := .ptr g.r.loc :: vs) link (insidePlan plan) legal ok rfl
    (dispatch plan ordinary) (by rw [inside_size]; omega)).trans ?_
  exact Segment.one rfl rfl

theorem raise (link : p = App.program) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+9 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination)
    (ordinary : Object.Ordinary k) (zero : b.allocations = 0)
    (safe : escapesCleanup g.ex k = false) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live (.propagate g.ex :: g.tail i k) vs g.aborted) := by
  refine (check link plan (by omega) type reference count).trans ?_
  have step := Charge.exception .allocation (i := Source.info "53:5" .void)
    (order := [0]) (vs := vs) (k := g.tail i k) (stack := .ptr g.r.loc :: vs)
    link (insidePlan plan) zero rfl (dispatch plan ordinary) (by rw [inside_size]; exact room)
    (by rw [inside_size]; exact safe)
  rw [inside_size] at step
  exact step

end Theseus.Library.Mini.Growth

/-! Both constructor exits retire the private capacity parameter and
receiver after the hook. Neither the returned allocation nor the active
exception is owned by the constructor frame. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed

def close (g : Growth) (m : Memory) : Memory :=
  ⟨(m.blocks.setIfInBounds g.arg.block none).setIfInBounds g.self.block none,
    g.f.named :: g.f.rest⟩

structure Returning (g : Growth) (m : Memory) : Prop where
  scopes : m.scopes = g.inside.scopes
  receiver : m.blocks[g.self.block]? = some (some (Method.self cls g.f.site.loc))
  capacity : m.blocks[g.arg.block]? = some (some (Method.param .int (.num g.cap)))

variable {g : Growth} {m : Memory} {k : Code} {vs : Stack} {p : Program}
  {i : Info} {j : Nat}

@[simp] theorem close_size (g : Growth) (m : Memory) :
    (g.close m).blocks.size = m.blocks.size := by simp [close]

theorem close_prior (lt : j < g.f.bs.size+5) :
    (g.close m).blocks[j]? = m.blocks[j]? := by
  simp [close,arg,self,show g.f.bs.size+5 ≠ j by omega,show g.f.bs.size+6 ≠ j by omega]

theorem close_last : (g.close m).blocks[g.table]? = m.blocks[g.table]? := by
  simp [close,arg,self,table]

namespace Returning

theorem leave (h : g.Returning m) :
    m.actions = [] ∧ m.leave.actions = [] ∧ m.leave.leave = g.close m := by
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  have exit : m.leave = ⟨m.blocks,g.scope :: g.f.named :: g.f.rest⟩ := by
    simp only [Memory.leave,h.scopes,inside,Memory.enter]
    rfl
  refine ⟨by simp only [Memory.actions,h.scopes,inside,Memory.enter]; rfl,?_,?_⟩
  · simp [exit,Memory.actions,scope,empty]
  rw [exit]
  let mid := Memory.mk m.blocks (g.f.named :: g.f.rest)
  change Method.release (Method.release mid g.arg.block) g.self.block = _
  rw [Method.release_param (m := mid) h.capacity]
  refine Method.release_param (t := .ptr ty) (v := .ptr g.f.site.loc) ?_
  change (m.blocks.setIfInBounds g.arg.block none)[g.self.block]? = _
  rw [Array.getElem?_setIfInBounds_ne (by simp [arg,self])]
  exact h.receiver

theorem normal (h : g.Returning m) :
    To p (.live (.leave :: g.endCtor i k) vs m)
      (.live (g.f.next i k) vs (g.close m)) := by
  obtain ⟨empty,pending,back⟩ := h.leave
  refine (To.leave empty).trans ?_
  refine To.step (u := .live (.leave :: .drop :: g.f.next i k) (.unit :: vs) m.leave) rfl rfl ?_
  rw [← back]
  exact (To.leave pending).trans (Segment.one rfl rfl)

theorem unwind (h : g.Returning m) :
    To p (.live (.propagate g.ex :: g.tail i k) vs m)
      (.live (.destroyMembers (.loc g.f.site.loc) :: .propagate g.ex ::
        .initLocal i g.f.binding g.f.site.loc :: k) vs (g.close m)) := by
  obtain ⟨empty,pending,back⟩ := h.leave
  rw [← back]
  exact (Arguments.propagate (rest := g.endCtor i k) rfl empty).trans
    ((Arguments.propagate (rest := .drop :: g.f.next i k) rfl pending).trans (Segment.one rfl rfl))

end Returning
end Theseus.Library.Mini.Growth

/-! After a successful charge the new-expression initializes every
pointer slot to null. The actual assignment evaluates its left operand
in the enlarged heap. It updates only the data member. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic

def Site.bindTable (s : Site) (m : Memory) (q : State) (j : Nat) :=
  put m s.data (OneField.member s.root 8 tableTy (.ptr q.ptr)) (.ptr ⟨j,0⟩)

theorem VectorAt.bindTable {s : Site} {m : Memory} {q : State} {phase : Phase}
    (h : VectorAt m s q phase) (j : Nat) :
    VectorAt (s.bindTable m q j) s {q with table := j} phase := by
  have rt := h.data.runtime
  have root := h.layout.direct.transport (out := s.bindTable m q j)
    (by simp [Site.bindTable,put,Site.loc,Site.data]) rt
  have plan := h.plan.transport (out := s.bindTable m q j)
    (by simp [Site.bindTable,put,Site.plan,Site.data]) rt
  have data := h.data.after (w := .ptr ⟨j,0⟩) trivial
  have count := h.count.transport (out := s.bindTable m q j)
    (by simp [Site.bindTable,put,Site.count,Site.data]) rt
  have cap := h.capacity.transport (out := s.bindTable m q j)
    (by simp [Site.bindTable,put,Site.capacity,Site.data]) rt
  exact ⟨⟨root,⟨_,plan.present⟩,⟨_,data.present⟩,⟨_,count.present⟩,⟨_,cap.present⟩⟩,
    plan,data,count,cap⟩

namespace Growth
variable {g : Growth} {b : Budget} {j : Nat} {p : Program}

def allocated (g : Growth) (b : Budget) :=
  install (g.charged b) (PointerArray.empty trackedTy g.cap)
def stored (g : Growth) (b : Budget) := g.f.site.bindTable (g.allocated b) g.initial g.table

theorem paid_size (h : PlanAt g.f.before g.r b) : (g.charged b).blocks.size = g.table := by
  rw [(paid h).2.size,inside_size]
  rfl

theorem apart (h : PlanAt g.f.before g.r b) (lo : g.f.bs.size ≤ j) : ¬g.r.owns j :=
  fun own => Nat.not_lt_of_ge lo (h.layout.bound own)

theorem paid_prior (h : PlanAt g.f.before g.r b)
    (lo : g.f.bs.size ≤ j) (hi : j < g.f.bs.size+7) :
    (g.charged b).blocks[j]? = g.inside.blocks[j]? :=
  (paid h).2.same j (by rw [inside_size]; exact hi) (apart h lo)

theorem new_slots (h : PlanAt g.f.before g.r b) (room : g.f.bs.size+9 ≤ 2^31)
    (legal : g.cap ≤ limit) :
    Eval p Source.newSlots (g.charged b) (.ptr g.state.ptr) (g.allocated b) := by
  have live := (paid h).1
  have change := (paid h).2
  have name : (g.charged b).lookup "d6" = .ok (.loc g.arg) := by
    simp only [Memory.lookup,change.scopes]; rfl
  have read := readCapacity (p := p) "54:25" name
    ((paid_prior h (by simp [arg]) (by simp [arg])).trans (g.capacity 4)) live.destroyed.runtime
  have scope : Scoped (g.charged b) := ⟨{},_,change.scopes,by simp⟩
  have size := paid_size h
  have alloc := allocate read scope (by rw [size];simp [table])
    (by rw [size]; unfold table;omega) legal
  unfold addr at alloc
  rw [size] at alloc
  exact alloc

theorem new_prior (h : PlanAt g.f.before g.r b) (lt : j < g.table) :
    (g.allocated b).blocks[j]? = (g.charged b).blocks[j]? := by
  simp only [allocated,install,Array.getElem?_push,paid_size h,ite_eq_right (Nat.ne_of_lt lt)]

theorem stored_prior (h : PlanAt g.f.before g.r b) (lt : j < g.table)
    (ne : g.f.site.data.block ≠ j) :
    (g.stored b).blocks[j]? = (g.charged b).blocks[j]? := by
  simp only [stored,Site.bindTable,put,Array.getElem?_setIfInBounds_ne ne,new_prior h lt]

theorem site (h : PlanAt g.f.before g.r b) :
    Inside (g.allocated b) g.f.site g.initial .constructing := by
  have same (j : Nat) (lo : g.f.bs.size ≤ j) (hi : j < g.f.bs.size+7) :
      (g.allocated b).blocks[j]? = g.inside.blocks[j]? :=
    (new_prior h (by unfold table;omega)).trans (paid_prior h lo hi)
  have rt : (g.allocated b).constantFloor = none := (paid h).1.destroyed.runtime
  refine ⟨(active h).transport ?_ rt,g.self,?_,?_⟩
  · intro j owned _
    exact same j owned.1 (Nat.lt_of_le_of_lt owned.2 (by simp [Fresh.site]))
  · simp only [Memory.lookup,allocated,install,(paid h).2.scopes]; rfl
  · apply loadReceiver
    exact (same _ (by simp [self]) (by simp [self])).trans (g.receiver 4)

theorem assign_step (h : PlanAt g.f.before g.r b) (room : g.f.bs.size+9 ≤ 2^31)
    (legal : g.cap ≤ limit) : Exec p assign (g.charged b) (g.stored b) :=
  Exec.discard (assign_after (new_slots h room legal) ((site h).data "54:5") (site h).vector.data)

theorem stored_size (h : PlanAt g.f.before g.r b) :
    (g.stored b).blocks.size = g.f.bs.size+9 := by
  simp only [stored,Site.bindTable,put,allocated,install,Array.size_setIfInBounds,
    Array.size_push,paid_size h]; rfl

theorem stored_exit (h : PlanAt g.f.before g.r b) : g.Returning (g.stored b) := by
  refine ⟨(paid h).2.scopes,?_,?_⟩
  · rw [stored_prior h (by simp [table,self]) (by simp [self,Fresh.site,Site.data]),
      paid_prior h (by simp [self]) (by simp [self])]
    exact g.receiver 4
  · rw [stored_prior h (by simp [table,arg]) (by simp [arg,Fresh.site,Site.data]),
      paid_prior h (by simp [arg]) (by simp [arg])]
    exact g.capacity 4

theorem stored_vector (h : PlanAt g.f.before g.r b) :
    VectorAt (g.stored b) g.f.site g.state .constructing := (site h).vector.bindTable g.table

theorem stored_table (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap) (legal : g.cap ≤ limit) :
    LiveTable (g.stored b) g.table (PointerArray.empty trackedTy g.cap) [] g.cap := by
  have rt := (paid h).1.destroyed.runtime
  have t := LiveTable.fresh (m := g.charged b) (by rw [paid_size h]; simp [table]) rt pos legal
  rw [paid_size h] at t
  refine ⟨pos,legal,t.space,t.table.transport ?_ rt⟩
  simp [stored,Site.bindTable,put,Site.data,Fresh.site,table,allocated]

end Growth
end Theseus.Library.Mini

/-! Publish a completed temporary and schedule exactly its destructor.
The shared budget and all pre-existing vector allocations survive. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed

def result (g : Growth) (b : Budget) : Memory :=
  let m := g.close (g.stored b)
  ⟨m.blocks.setIfInBounds g.f.bs.size (some (g.f.site.header .live)),
    g.f.scheduled :: g.f.rest⟩

variable {g : Growth} {b : Budget} {j : Nat} {p : Program} {i : Info}
  {ref bound : Expr} {k : Code} {vs : Stack}

theorem publish {m : Memory} {f : Fresh}
    (scopes : m.scopes = f.named :: f.rest)
    (header : m.blocks[f.site.loc.block]? = some (some (f.site.header .constructing))) :
    m.onExit dtorName (.loc f.site.loc) =
      ⟨m.blocks.setIfInBounds f.bs.size (some (f.site.header .live)),f.scheduled :: f.rest⟩ := by
  simp only [Memory.onExit,Memory.markLive,header,scopes]
  rfl

theorem register (h : PlanAt g.f.before g.r b) :
    (g.close (g.stored b)).onExit dtorName (.loc g.f.site.loc) = g.result b := by
  have header := (stored_vector h).layout.direct.present
  have present := (close_prior (m := g.stored b) (g := g) (j := g.f.site.loc.block)
    (by simp [Fresh.site,Site.loc])).trans header
  exact publish (m := g.close (g.stored b)) (f := g.f) rfl present

theorem result_size (h : PlanAt g.f.before g.r b) :
    (g.result b).blocks.size = g.f.bs.size+9 := by simp [result,stored_size h]

theorem result_header (h : PlanAt g.f.before g.r b) :
    (g.result b).blocks[g.f.site.loc.block]? = some (some (g.f.site.header .live)) := by
  simp [result,Site.loc,Fresh.site,stored_size h]

theorem keep (ne : g.f.bs.size ≠ j) :
    (g.result b).blocks[j]? = (g.close (g.stored b)).blocks[j]? := by
  simp [result,ne]

theorem result_member (ne : g.f.bs.size ≠ j) (hi : j ≤ g.f.bs.size+4) :
    (g.result b).blocks[j]? = (g.stored b).blocks[j]? :=
  (keep ne).trans (close_prior (by omega))

theorem result_runtime (h : PlanAt g.f.before g.r b) :
    (g.result b).constantFloor = none := by
  have rt := h.destroyed.runtime
  simp only [Memory.constantFloor,result,Fresh.scheduled,Memory.schedule,
    Fresh.named,Fresh.before] at rt ⊢
  exact rt

theorem result_vector (h : PlanAt g.f.before g.r b) :
    VectorAt (g.result b) g.f.site g.state := by
  have v := stored_vector h
  have rt : (g.result b).constantFloor = none := result_runtime h
  have p := v.plan.transport (out := g.result b) (result_member
    (by simp [Site.plan,Fresh.site]) (by simp [Site.plan,Fresh.site])) rt
  have d := v.data.transport (out := g.result b) (result_member
    (by simp [Site.data,Fresh.site]) (by simp [Site.data,Fresh.site])) rt
  have c := v.count.transport (out := g.result b) (result_member
    (by simp [Site.count,Fresh.site]) (by simp [Site.count,Fresh.site])) rt
  have a := v.capacity.transport (out := g.result b) (result_member
    (by simp [Site.capacity,Fresh.site]) (by simp [Site.capacity,Fresh.site])) rt
  exact ⟨⟨⟨nonzero h,result_header h,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩,
    ⟨_,p.present⟩,⟨_,d.present⟩,⟨_,c.present⟩,⟨_,a.present⟩⟩,p,d,c,a⟩

theorem result_prior (h : PlanAt g.f.before g.r b) (lt : j < g.f.bs.size) :
    (g.result b).blocks[j]? = (g.charged b).blocks[j]? :=
  (result_member (Nat.ne_of_gt lt) (by omega)).trans (stored_prior h
    (by unfold table; omega) (by simp [Fresh.site,Site.data]; omega))

theorem result_plan (h : PlanAt g.f.before g.r b) :
    PlanAt (g.result b) g.r (b.spend .allocation) :=
  (paid h).1.transport (fun _ own _ => result_prior h (h.layout.bound own)) (result_runtime h)

theorem result_ready (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap) (legal : g.cap ≤ limit) :
    Ready (g.result b) g.f.site g.state := by
  have v := result_vector h
  have table : Backing (g.result b) g.table [] g.cap :=
    (Backing.live (stored_table h pos legal)).transport
      ((keep (by simp [table])).trans close_last) v.data.runtime
  refine Ready.build v (result_plan h).layout table (by simp [state])
    ⟨Nat.zero_le _,legal,by simp [state],.nil,by simp [state,Mini.inside]⟩ ?_ ?_
  · rintro j (member | ⟨_,rfl⟩ | ⟨_,hx,_⟩)
    · exact apart h member.1
    · exact apart h (by simp [state,Growth.table])
    · cases hx
  · rintro j own (⟨_,rfl⟩ | ⟨_,hx,_⟩)
    · have upper : g.state.table ≤ g.f.bs.size+4 := own.2
      simp [state,Growth.table] at upper
    · cases hx

theorem created (h : PlanAt g.f.before g.r b) : g.Created (g.result b) := by
  refine ⟨rfl,result_runtime h,result_size h,?_,?_⟩
  · intro j lo hi
    rw [keep (by omega)]
    unfold table at hi
    have fin : j = g.f.bs.size+5 ∨ j = g.f.bs.size+6 ∨ j = g.f.bs.size+7 := by omega
    rcases fin with rfl|rfl|rfl
    · simp [close,self,arg,stored_size h]
    · simp [close,self,arg,stored_size h]
    · simp only [close,arg,self,Array.getElem?_setIfInBounds_ne (by omega : g.f.bs.size+5 ≠ g.f.bs.size+7),
        Array.getElem?_setIfInBounds_ne (by omega : g.f.bs.size+6 ≠ g.f.bs.size+7)]
      rw [stored_prior h (by simp [table]) (by simp [Fresh.site,Site.data])]
      exact (paid h).2.retired _ (by rw [inside_size]) (by rw [paid_size h]; simp [table])
  · intro j lt no
    rw [result_prior h lt,(paid h).2.same _ (by rw [inside_size]; omega) no]
    exact g.earlier _ _ lt

theorem success (link : p = App.program) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+9 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination)
    (ordinary : Object.Ordinary k) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (limitOK : g.cap ≤ limit) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live k vs (g.result b)) := by
  refine (charge link plan room type reference count ordinary legal ok).trans ?_
  refine (assign_step plan room limitOK _ _).trans ((stored_exit plan).normal.trans ?_)
  refine (To.register dtorName (.loc g.f.site.loc)).trans ?_
  rw [register plan]
  refine RecordLocal.finish (id := g.f.id) (cls := cls) ?_
  simp only [Memory.phaseAt,result_header plan,show g.f.site.loc.block ≠ 0 from nonzero plan]
  rfl

end Theseus.Library.Mini.Growth

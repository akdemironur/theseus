import Theseus.Library.Ring.IndexFrame

/-! The selected boolean tag in normalize_ has an empty base. A
full-expression constructs the derived temporary with its base, then
a distinct integral_constant object for the by-value parameter. -/
namespace Theseus.Library.Ring.Tag
open Logic IndexFrame

def derivedName := "nonstd::ring_span_lite::std17::bool_constant<false>"
def baseId := "base:" ++ tagName
def baseField : Param := ⟨baseId,.record tagName,false⟩
def derivedRecord : Record := ⟨derivedName,[baseField],none,[],false,[]⟩
def baseRecord : Record := ⟨tagName,[],none,[],false,[]⟩

variable {p : Program}

theorem derived_def (link : Header.Linked library p) :
    p.records.find? (·.name == derivedName) = some derivedRecord := link.record rfl
theorem base_def (link : Header.Linked library p) :
    p.records.find? (·.name == tagName) = some baseRecord := link.record rfl

set_option maxRecDepth 5000 in
theorem layout (link : Header.Linked library p) :
    Memory.layout p.records (p.records.length+1) [baseField] = .ok ⟨1,1,[(0,1)]⟩ := by
  obtain ⟨tail,eq⟩ := List.prefix_iff_eq_take.mpr link.records
  rw [← eq,List.length_append,Nat.add_comm library.records.length]
  rfl'

variable (m : Memory)

def root : Addr := ⟨m.blocks.size,0⟩
def base : Addr := ⟨m.blocks.size+1,0⟩
def copy : Addr := ⟨m.blocks.size+2,0⟩

def header (phase : Phase) : Block :=
  {storage := .auto,phase,ty := some (.record derivedName), size := 1, fill := .uninit,
   cells := ∅, fields := [⟨baseId,false,some (base m),0⟩], recordBytes := 1, zeroed := true}

def child (phase : Phase) (adopted : Bool) : Block :=
  {storage := .member,phase,ty := some (.record tagName), size := 1, fill := .num 0,
   cells := ∅, position := some (m.blocks.size,0), derivedRoot := some (root m),
   recordBytes := if phase == .reserved then 0 else 1, zeroed := phase != .reserved,
   destructor := if adopted then some "" else none}

def param (phase : Phase) : Block :=
  {storage := .auto,phase,ty := some (.record tagName), size := 1, fill := .uninit,
   cells := ∅, recordBytes := 1}

def pair (r b : Phase) (adopted : Bool) : Object.StorageMap :=
  (m.blocks.push (some (header m r))).push (some (child m b adopted))

def allocated : Memory :=
  ⟨pair m .constructing .reserved false,{owned := [m.blocks.size]} :: m.scopes⟩

def started : Memory :=
  ⟨pair m .constructing .constructing false,
    {owned := [m.blocks.size+1,m.blocks.size]} :: m.scopes⟩

def registered : Memory :=
  ⟨pair m .constructing .live false,
    {owned := [m.blocks.size+1,m.blocks.size],exits := [("",.loc (base m))]} :: m.scopes⟩

def nested : Memory :=
  ⟨pair m .constructing .live true,{owned := [m.blocks.size]} :: m.scopes⟩

def materialized : Memory :=
  ⟨pair m .live .live true,
    {owned := [m.blocks.size],exits := [("",.loc (root m))]} :: m.scopes⟩

def pending : Memory :=
  ⟨(pair m .live .live true).push (some (param .constructing)),
    {owned := [m.blocks.size+2,m.blocks.size],exits := [("",.loc (root m))]} :: m.scopes⟩

def ready : Memory :=
  ⟨(pair m .live .live true).push (some (param .live)),
    {owned := [m.blocks.size+2,m.blocks.size],
     exits := [("",.loc (copy m)),("",.loc (root m))]} :: m.scopes⟩

variable {m}

theorem present : (ready m).element (copy m) = .ok (param .live) := by
  simp [Memory.element,Memory.storageAt,ready,pair,copy,param,Array.getElem_push]

set_option maxHeartbeats 600000 in
theorem reserve (link : Header.Linked library p) (nz : m.blocks.size ≠ 0)
    (space : m.blocks.size+3 ≤ 2^31) :
    m.enter.beginRecord [baseField] (some (.record derivedName)) p.records none none true none =
      .ok (allocated m,.loc (root m)) := by
  have lo : ¬ m.blocks.size ≥ 2^31 := by omega
  have hi : ¬ m.blocks.size+1 ≥ 2^31 := by omega
  simp only [Memory.beginRecord,Memory.retainedMember?,Memory.record,Memory.enter,layout link,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  simp [Memory.reserveMember,Memory.reserve,Memory.storageAt,Memory.element,
    lo,hi,nz,Bind.bind,Except.bind,Pure.pure,Except.pure,baseField,List.foldlM,
    show Memory.isBaseSlot ⟨baseId,.record tagName,false⟩ = true by decide +kernel,
    Array.getElem_push,Array.setIfInBounds,Array.set_push]
  rw [ite_eq_left (by omega)]
  exact ⟨rfl,rfl⟩

theorem pair_root {r b : Phase} {d : Bool} :
    (pair m r b d)[(root m).block]? = some (some (header m r)) := by
  simp [pair,root,Array.getElem?_push]

theorem pair_base {r b : Phase} {d : Bool} :
    (pair m r b d)[(base m).block]? = some (some (child m b d)) := by
  simp [pair,base,Array.getElem_push]

theorem root_element {r b : Phase} {d : Bool} {s : List Scope}
    (nz : m.blocks.size ≠ 0) :
    (Memory.mk (pair m r b d) s).element (root m) = .ok (header m r) := by
  simp [Memory.element,Memory.storageAt,show (root m).block ≠ 0 from nz,pair_root]
  exact Nat.zero_lt_one

theorem base_element {r b : Phase} {d : Bool} {s : List Scope} :
    (Memory.mk (pair m r b d) s).element (base m) = .ok (child m b d) := by
  simp [Memory.element,Memory.storageAt,show (base m).block ≠ 0 by simp [base],pair_base]
  exact Nat.zero_lt_one

theorem root_at (nz : m.blocks.size ≠ 0) :
    (allocated m).element (root m) = .ok (header m .constructing) := root_element nz

theorem beginBase (nz : m.blocks.size ≠ 0) :
    (allocated m).beginRecord [] (some (.record tagName)) p.records none
      (some (.loc (root m))) true (some (base m)) =
      .ok (started m,.loc (base m)) := by
  have reserved : (allocated m).element (base m) = .ok (child m .reserved false) := base_element
  have held : (allocated m).retainedMember? (some (base m)) = none := by
    simp [Memory.retainedMember?,allocated,pair_base,child]
  have storage : (allocated m).storageAt (base m) = .ok (child m .reserved false) := by
    simp [Memory.storageAt,allocated,pair_base,show (base m).block ≠ 0 by simp [base]]
  rw [Memory.beginRecord,held]
  simp only [Memory.record,show (allocated m).scopes = {owned := [m.blocks.size]} :: m.scopes
    by rfl,root_at nz,reserved,storage,Bind.bind,Except.bind,Pure.pure,Except.pure]
  change Except.ok (Memory.mk ((allocated m).blocks.setIfInBounds (base m).block
      (some (child m .constructing false))) (started m).scopes,Value.loc (base m)) = _
  simp [allocated,pair,base,started,Array.setIfInBounds,Array.set_push]

theorem locEq (a b : Addr) :
    (Value.loc a == Value.loc b) = (a.block == b.block && a.index == b.index) := by
  cases a; cases b; rfl

theorem addrEq (a b : Addr) :
    (a == b) = (a.block == b.block && a.index == b.index) := by
  cases a; cases b; rfl

theorem registerBase : (started m).onExit "" (.loc (base m)) = registered m := by
  simp only [Memory.onExit,started,Memory.markLive,pair_base]
  simp [Memory.schedule,show (Phase.constructing == Phase.constructing) = true by rfl,
    pair,base,child,Array.setIfInBounds,Array.set_push]
  rfl'

theorem adopt (nz : m.blocks.size ≠ 0) :
    (registered m).initField (.loc (root m)) baseField (.loc (base m)) = .ok (nested m) := by
  have re : (registered m).element (root m) = .ok (header m .constructing) := root_element nz
  have be : (registered m).element (base m) = .ok (child m .live false) := base_element
  have position : (registered m).rootPosition (registered m).blocks.size (root m).block =
      some (m.blocks.size,0) := by
    rw [show (registered m).blocks.size = m.blocks.size+1+1 by simp [registered,pair],
      Memory.rootPosition]
    simp only [registered,pair_root]; rfl
  simp only [Memory.initField,baseField,Memory.adopt,re,be,position,Bind.bind,Except.bind,
    Pure.pure,Except.pure]
  simp [header,child,registered,Memory.detach,root,base,bne,locEq,addrEq,
    show (Phase.live == Phase.live) = true by rfl,
    show (Storage.member == Storage.member) = true by rfl,
    show (Ty.record tagName == Ty.record tagName) = true by rfl,
    show Memory.isBaseSlot ⟨baseId,.record tagName,false⟩ = true by decide +kernel,
    pair,Array.setIfInBounds,Array.set_push,Pure.pure,Except.pure]
  rfl'

theorem registerDerived :
    (nested m).onExit "" (.loc (root m)) = materialized m := by
  simp only [Memory.onExit,nested,Memory.markLive,pair_root]
  simp [Memory.schedule,show (Phase.constructing == Phase.constructing) = true by rfl,
    pair,root,header,Array.setIfInBounds,Array.set_push,
    show m.blocks.size < m.blocks.size+1+1 by omega]
  rfl'

theorem beginCopy (space : m.blocks.size + 3 ≤ 2^31) :
    (materialized m).beginRecord [] (some (.record tagName)) p.records none none false none =
      .ok (pending m,.loc (copy m)) := by
  have empty : Memory.layout p.records (p.records.length+1) [] = .ok ⟨1,1,[]⟩ := rfl
  have bound : ¬ m.blocks.size+1+1 ≥ 2^31 := by omega
  simp [Memory.beginRecord,Memory.retainedMember?,Memory.record,Memory.reserve,Memory.storageAt,
    materialized,pair,bound,empty,Array.getElem_push,Array.setIfInBounds,Array.set_push,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨rfl,rfl⟩

theorem registerCopy : (pending m).onExit "" (.loc (copy m)) = ready m := by
  simp [Memory.schedule,show (Phase.constructing == Phase.constructing) = true by rfl,
    bne,locEq,root,Memory.onExit,pending,Memory.markLive,pair,copy,param,
    Array.getElem_push,Array.setIfInBounds,Array.set_push]
  rfl'

end Theseus.Library.Ring.Tag

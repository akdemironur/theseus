import ArrayState

namespace Transfer.Array
open Theseus Theseus.Framework Theseus.Framework.Automatic Theseus.Library
open Logic Logic.Indexed

/-- Constructor context with an arbitrary earlier heap and an arbitrary enclosing
scope. The frontier pays for the header, member array and receiver parameter. -/
structure Fresh where
  bs : Object.StorageMap
  id : String
  current : Scope
  rest : List Scope
  zero : bs[0]? = some none
  room : bs.size + 3 ≤ 2^31
  rt : Object.Runtime (current :: rest)

namespace Fresh
variable (f : Fresh)

def before : Memory := ⟨f.bs,f.current :: f.rest⟩
def item : Item := ⟨f.id,f.bs.size,shape.initial f.bs.size⟩
def loc := (site f.item).loc
def array := (site f.item).field
def binding := Param.mk f.id (.record shape.name) false
def named : Scope :=
  {f.current with names := (f.id,f.loc) :: f.current.names,owned := f.bs.size :: f.current.owned}

def reserved : Block :=
  {storage := .auto, size := 1, ty := some (.record shape.name), fill := .uninit, cells := ∅
   phase := .reserved, localDecl := some f.id}

def blank : Block :=
  {storage := .member, size := 2, ty := some .int, fill := .uninit, cells := ∅
   phase := .reserved, position := some (f.bs.size,0)}

def destination : Memory := ⟨f.bs.push (some f.reserved),f.named :: f.rest⟩

def header := (site f.item).header .constructing

def storage (field : Block) : Memory :=
  ⟨(f.bs.push (some f.header)).push (some field),f.named :: f.rest⟩

def active (field : Block) := Method.frame shape.name f.loc .none (f.storage field)

def resumeAt (i : Info) (k : Code) :=
  Instr.register shape.dtor (.loc f.loc) :: .initLocal i f.binding f.loc :: k

def pending (i : Info) (k : Code) :=
  Instr.endCall shape.ctor .void :: .barrier :: .drop :: f.resumeAt i k

theorem nz : f.bs.size ≠ 0 := Nat.ne_of_gt (_root_.Array.getElem?_eq_some_iff.mp f.zero).choose

theorem reserve : f.before.reserveLocal f.binding = .ok (f.destination,f.loc) := by
  have room := f.room
  have limit : ¬ f.before.blocks.size ≥ 2^31 := by change ¬ f.bs.size ≥ 2^31; omega
  simp [Memory.reserveLocal,binding,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

variable {p : Program} {i : Info} {k : Code} {vs : Stack}

theorem start :
    To p (.live (.exec (.seq [.decl f.binding (.construct i shape.ctor [])]) :: k) vs f.before)
      (.live (.construct i shape.ctor [] :: .initLocal i f.binding f.loc :: k) vs f.destination) := by
  let rest := Instr.initLocal i f.binding f.loc :: k
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.construct i shape.ctor []) :: rest) vs f.destination) ?_ rfl ?_
  · change [startLocal f.binding (.construct i shape.ctor []) k vs f.before] = _
    unfold startLocal
    rw [f.reserve]
    rfl
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | construct => simp [ctorCode,shape]; exact .refl
  | ctorOrder _ _ order =>
    have mem := mem_permutations_iff.mpr order
    change _ ∈ [[]] at mem
    obtain rfl := List.mem_singleton.mp mem
    simp [ctorCode,shape]
    exact .refl

def field : Param := ⟨key,.array .int 2,false⟩

theorem beginRecord (p : Program) :
    f.destination.beginRecord layoutOf.record.fields (some (.record shape.name)) p.records
      none none false (some f.loc) = .ok (f.storage f.blank,.loc f.loc) := by
  have elem : f.destination.element f.loc = .ok f.reserved := by
    simp [Memory.element,Memory.storageAt,destination,loc,OneField.Site.loc,item,site,f.nz,reserved]
  have storageAt : f.destination.storageAt f.loc = .ok f.reserved := by
    simp [Memory.storageAt,destination,loc,OneField.Site.loc,item,site,f.nz]
  have cap : ¬ f.destination.blocks.size ≥ 2^31 := by
    have room := f.room
    simp [destination]
    omega
  have allocate : f.destination.reserveMember (.array .int 2) (f.bs.size,0) 8 false =
      .ok (⟨f.destination.blocks.push (some f.blank),f.named :: f.rest⟩,f.array) := by
    simp [Memory.reserveMember,Memory.reserve,cap]
    rw [show f.destination.blocks.size = f.bs.size + 1 from _root_.Array.size_push _]
    rfl
  have held : f.destination.retainedMember? (some f.loc) = none := by
    simp [Memory.retainedMember?,loc,OneField.Site.loc,site,item,destination,reserved]
  rw [Memory.beginRecord,held]
  have fields : layoutOf.record.fields = [field] := rfl
  have layout : Memory.layout p.records (p.records.length+1) [field] =
      .ok ⟨8,4,[(0,8)]⟩ := rfl
  simp only [fields,Memory.record,show f.destination.scopes = f.named :: f.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,elem,storageAt,
    Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  have dest : (f.loc.index == 0 && f.reserved.phase == Phase.reserved &&
      f.reserved.ty == some (.record shape.name) && (f.reserved.storage == Storage.member ||
      f.named.owned.contains f.loc.block)) = true := by
    change (true && (f.bs.size :: f.current.owned).contains f.bs.size) = true
    simp
  rw [ite_eq_left dest]
  simp only [List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,field,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.loc.block = f.bs.size by rfl,allocate,
    show Memory.isBaseSlot ⟨key,.array .int 2,false⟩ = false by rfl,Bool.false_eq_true,↓reduceIte]
  simp [destination,_root_.Array.setIfInBounds,_root_.Array.set_push,Nat.add_assoc]
  rfl

theorem direct (field : Block) :
    Method.Direct (f.storage field) f.loc f.header shape.name := by
  refine ⟨f.nz,?_,Nat.zero_lt_one,rfl,.inr (.inr rfl),rfl,rfl,rfl,f.rt⟩
  simp only [storage,loc,OneField.Site.loc,site,item,_root_.Array.getElem?_push,_root_.Array.size_push]
  repeat' first | rfl | omega | split

theorem launch (link : Header.Linked library p) (type : i.ty = .record shape.name) :
    To p (.live (.construct i shape.ctor [] :: .initLocal i f.binding f.loc :: k) vs f.destination)
      (.live (.exec initialise.fn.body :: f.pending i k) vs (f.active f.blank)) := by
  have room : (f.storage f.blank).blocks.size + Method.Arg.none.cost ≤ 2^31 := by
    simp only [storage,_root_.Array.size_push,Method.Arg.cost]
    exact f.room
  have h := f.direct f.blank
  have call := Method.enterFunction_eq (arg := .none) (k := .drop :: f.resumeAt i k) (setup := [])
    (vs := vs) (code := initialise.fn.body) (result := .void) (barrier := true)
    (initialise.link link).found h.runtime room trivial h.recordName
  have enter : constructorBody p i shape.ctor layoutOf.record (.loc f.loc) [] vs
      (f.resumeAt i k) (f.storage f.blank) = .ok (.live
        (.exec initialise.fn.body :: f.pending i k) vs (f.active f.blank)) := by
    change ((f.storage f.blank).address (.loc f.loc)).bind (fun ptr =>
      enterFunction p shape.ctor [ptr] (.drop :: f.resumeAt i k) vs (f.storage f.blank)) = _
    rw [h.address]
    exact call
  refine Segment.one ?_ rfl
  change [constructObject p i shape.ctor [] (.initLocal i f.binding f.loc :: k) vs f.destination false] = _
  have cls : p.records.find? (·.name == shape.name) = some layoutOf.record := (layoutOf.link link).found
  simp only [constructObject,type,cls]
  change [Theseus.checked i ((f.destination.beginRecord layoutOf.record.fields
    (some (.record shape.name)) p.records none none false (some f.loc)).bind (fun next =>
      constructorBody p i shape.ctor layoutOf.record next.2 [] vs
        (.register shape.dtor next.2 :: .initLocal i f.binding f.loc :: k) next.1))] = _
  rw [f.beginRecord]
  exact congrArg (fun t => [Theseus.checked i t]) enter

end Fresh
end Transfer.Array

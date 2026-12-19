import Theseus.Logic.CounterAllocation

/-! Reserve a fresh root and member, then bind the receiver and parameter. -/
namespace Theseus.Logic.Counter.Fresh
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable (f : Fresh) (n : Int)

theorem allocate_root : f.before.reserveLocal f.binding = .ok (f.destination,f.root) := by
  have cap : ¬ f.before.blocks.size ≥ 2^31 := by
    have h := f.room
    change ¬ f.bs.size ≥ 2^31
    omega
  simp [Memory.reserveLocal,binding,Memory.reserve,cap,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem start_root :
    f.destination.beginRecord [⟨"d1",.int,false⟩] (some ty) counter.records none none false
      (some f.root) = .ok (f.started,.loc f.root) := by
  have elem : f.destination.element f.root = .ok f.reserved := by
    simp [Memory.element,Memory.storageAt,destination,root,addr,f.nz,reserved]
  have storage : f.destination.storageAt f.root = .ok f.reserved := by
    simp [Memory.storageAt,destination,root,addr,f.nz]
  have cap : ¬ f.destination.blocks.size ≥ 2^31 := by
    have h := f.room
    simp [destination]
    omega
  have allocate : f.destination.reserveMember .int (f.bs.size,0) 4 false =
      .ok (⟨f.destination.blocks.push (some f.uninit),f.named :: f.rest⟩,f.field) := by
    simp [Memory.reserveMember,Memory.reserve,cap]
    rw [show f.destination.blocks.size = f.bs.size + 1 from Array.size_push _]
    rfl
  have held : f.destination.retainedMember? (some f.root) = none := by
    simp [Memory.retainedMember?,root,addr,destination,reserved]
  rw [Memory.beginRecord,held]
  have layout :
      Memory.layout counter.records (counter.records.length + 1) [⟨"d1",.int,false⟩] =
        .ok ⟨4,4,[(0,4)]⟩ := by rfl
  simp only [Memory.record,show f.destination.scopes = f.named :: f.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,elem,storage, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  have dest : (f.root.index == 0 && f.reserved.phase == Phase.reserved && f.reserved.ty == some ty &&
      (f.reserved.storage == Storage.member || f.named.owned.contains f.root.block)) = true := by
    change (true && (f.bs.size :: f.s.owned).contains f.bs.size) = true
    simp
  rw [ite_eq_left dest]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldlM_cons, List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.root.block = f.bs.size by rfl,allocate,
    show Memory.isBaseSlot ⟨"d1",.int,false⟩ = false by rfl, Bool.false_eq_true,↓reduceIte]
  simp [destination,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl


theorem start_element :
    f.started.element f.root = .ok f.building := by
  simp [Memory.element,Memory.storageAt,root,addr,started,f.nz,Array.getElem?_push]
  rfl

theorem start_call (k : Code) (vs : Stack) :
    enterFunction counter ctor [.ptr f.root,.num n] k vs f.started =
      .ok (.live (.exec counter.funcs[0]!.body :: .endCall ctor .void :: k) vs
        (f.inside n f.uninit)) := by
  have name : f.started.recordName (.ptr f.root) = .ok "Counter" := by
    simp only [Memory.recordName,Memory.receiver,Memory.deref,Memory.recordAt,f.start_element,
      Bind.bind,Except.bind,Pure.pure,Except.pure,show f.building.elements = none by rfl]
    rfl
  have runtime : f.started.inConstant = false := by
    have ok : f.started.constantFloor = none := f.runtime
    simp [Memory.inConstant,ok]
  let mid : Memory :=
    ⟨f.started.blocks.push (some f.receiver),
      {names := [("this",f.self)],owned := [f.self.block]} :: f.named :: f.rest⟩
  have capacity := f.room
  have fst : bindParam f.started.enter ⟨"this",.ptr ty,false⟩ (.ptr f.root) = .ok mid := by
    have size : f.started.enter.blocks.size = f.bs.size + 2 := by
      simp [Memory.enter,started,Nat.add_assoc]
    have limit : ¬ f.started.enter.blocks.size ≥ 2^31 := by omega
    simp [bindParam, Memory.bind, Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have snd : bindParam mid ⟨"d0",.int,false⟩ (.num n) = .ok (f.inside n f.uninit) := by
    have size : mid.blocks.size = f.bs.size + 3 := by simp [mid,started,Nat.add_assoc]
    have limit : ¬ mid.blocks.size ≥ 2^31 := by omega
    simp [bindParam, Memory.bind, Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have lookup : counter.funcs.find? (·.name == ctor) =
      some ⟨ctor,[⟨"this",.ptr ty,false⟩,⟨"d0",.int,false⟩],.void,counter.funcs[0]!.body,false⟩ := rfl
  simp [enterFunction,lookup,runtime,name,List.foldlM,fst,snd,Bind.bind,Except.bind,Pure.pure,Except.pure]

def next (i : Info) (k : Code) :=
  Instr.register "" (.loc f.root) :: .initLocal i f.binding f.root :: k

def suffixK (i : Info) (k : Code) :=
  Instr.endCall ctor .void :: .drop :: f.next i k

theorem launch (i : Info) (type : i.ty = ty) (k : Code) (vs : Stack) :
    launchCtor counter i ctor [0] (.initLocal i f.binding f.root :: k) (.num n :: vs)
      f.destination false =
    .live (.exec counter.funcs[0]!.body :: f.suffixK i k) vs (f.inside n f.uninit) := by
  have address : f.started.address (.loc f.root) = .ok (.ptr f.root) := by
    simp only [Memory.address, f.start_element, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl
  have start : f.destination.beginRecord [⟨"d1",.int,false⟩] (some (.record "Counter"))
      counter.records none none false (some f.root) = .ok (f.started,.loc f.root) := f.start_root
  have lookup : counter.records.find? (·.name == "Counter") =
      some ⟨"Counter",[⟨"d1",.int,false⟩],none,[],false,[]⟩ := rfl
  have launch : constructorBody counter i ctor
      ⟨"Counter",[⟨"d1",.int,false⟩],none,[],false,[]⟩ (.loc f.root)
      [.num n] vs (f.next i k) f.started =
      .ok (.live (.exec counter.funcs[0]!.body :: f.suffixK i k) vs (f.inside n f.uninit)) := by
    change (f.started.address (.loc f.root)).bind (fun ptr =>
      enterFunction counter ctor [ptr,.num n] (.drop :: f.next i k) vs f.started) = _
    rw [address]
    exact f.start_call n _ _
  change constructObject counter i ctor [0] (.initLocal i f.binding f.root :: k)
    (.num n :: vs) f.destination false = _
  unfold constructObject
  rw [type]
  unfold ty
  simp only [lookup]
  change checked i ((f.destination.beginRecord [⟨"d1",.int,false⟩] (some (.record "Counter"))
      counter.records none none false (some f.root)).bind (fun result =>
      constructorBody counter i ctor
        ⟨"Counter",[⟨"d1",.int,false⟩],none,[],false,[]⟩ result.2
        [.num n] vs (.register "" result.2 :: .initLocal i f.binding f.root :: k) result.1)) = _
  rw [start]
  exact congrArg (checked i) launch

end Theseus.Logic.Counter.Fresh

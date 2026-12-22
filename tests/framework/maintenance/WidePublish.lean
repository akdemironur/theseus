import WideInit

namespace OwnerReset.Wide.Init
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed
open Theseus.Framework (Extension)
open OwnerDestroy (dropB)

variable {p : Program} {m : Memory} {q : Unique.Point} {k : Code} {vs : Stack}
  {l : Labels} {ss : List Stmt} {i : Info}

theorem launch (src : Wide.Checked p l ss) (nz : m.blocks.size ≠ 0)
    (rt : m.constantFloor = none) (room : m.blocks.size + 5 ≤ 2^31) :
    To p (.live (.construct l.construction adopt.key [0] :: l.initCode m k)
        (Unique.ptr q :: vs) (reserved m))
      (.live (.exec l.create.body :: .endCall adopt.key .void :: .barrier :: .drop ::
        resume m l.construction k) vs (frame m q (start m))) := by
  have recd : p.records.find? (·.name == cls) = some layout := by
    rw [← List.head?_filter,src.schema]; rfl
  have h : Method.Direct (start m) (temp m).loc ((temp m).header .constructing) cls := active nz rt
  have call := Method.enterFunction_eq (arg := arg q) (k := .drop :: resume m l.construction k)
    (setup := []) (vs := vs) (fn := adopt.key) (result := .void) (code := l.create.body)
    (barrier := true) src.lookupCtor h.runtime (by
      change (start m).blocks.size+2 ≤ _
      rw [start,size]; omega) trivial h.recordName
  have enter : constructorBody p l.construction adopt.key layout (.loc (temp m).loc)
      (arg q).values vs (resume m l.construction k) (start m) = .ok (.live
        (.exec l.create.body :: .endCall adopt.key .void :: .barrier :: .drop ::
          resume m l.construction k) vs (frame m q (start m))) := by
    simp only [constructorBody,show rowSetup l.construction (.loc (temp m).loc) layout.fields
      (start m) = .ok [] by rfl,h.address,Bind.bind,Except.bind]
    exact call
  refine Segment.one ?_ rfl
  change [constructObject p l.construction adopt.key [0] (l.initCode m k) (Unique.ptr q :: vs)
    (reserved m) false] = _
  have args : gather [0] (Unique.ptr q :: vs) = ((arg q).values,vs) := by
    rw [Unique.point_ptr]; rfl
  simp only [constructObject,show l.construction.ty = .record cls by rfl,recd,args]
  change [Theseus.checked l.construction (((reserved m).beginRecord layout.fields (some (.record cls))
    p.records none none false (some (temp m).loc)).bind (fun next =>
      constructorBody p l.construction adopt.key layout next.2 (arg q).values vs
      (.register dropB.call.key next.2 :: l.initCode m k) next.1))] = _
  rw [beginRecord p nz (by omega)]
  exact congrArg (fun t => [Theseus.checked l.construction t]) enter

theorem input (rt : m.constantFloor = none) (pos : String) :
    Eval p (Source.read pos "d0") (frame m q (tagged m)) (Unique.ptr q) (frame m q (tagged m)) := by
  let f := Extension.call cls (temp m).loc (arg q)
  let d : Addr := ⟨(tagged m).blocks.size+1,0⟩
  have found : (f.apply (tagged m)).lookup "d0" = .ok (.loc d) := rfl
  have slot : Slot (f.apply (tagged m)) d (Method.param (.ptr .int) (.ptr (Unique.pointAddr q))) 0
      (.ptr .int) .live (.ptr (Unique.pointAddr q)) :=
    ⟨Nat.succ_ne_zero _,by simp only [d,f,Extension.call,Method.frame,arg,Method.Arg.attach,
      Array.getElem?_push,Array.size_push,↓reduceIte],Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,
      f.runtime _ rt⟩
  rw [Unique.point_ptr]
  exact eval_read (Eval.var found) slot (by intro eq; cases eq)

theorem register (m : Memory) (q : Unique.Point) :
    (Method.padded (finish m q) 2).onExit dropB.call.key (.loc (temp m).loc) = adopted m q := by
  have present : (Method.padded (finish m q) 2).blocks[(temp m).loc.block]? =
      some (some ((temp m).header .constructing)) := (kept m q .constructing 2).1
  have sc : (Method.padded (finish m q) 2).scopes = named m :: m.scopes := rfl
  simp only [Memory.onExit,Memory.markLive,present,sc]
  simp [adopted,installed,scheduled,Memory.schedule,named,finish,scratch,Method.padded,
    Object.holes,temp,Site.loc,Array.setIfInBounds,Array.set_push,
    show m.blocks.size < m.blocks.size+2 by omega,
    show m.blocks.size < m.blocks.size+3 by omega,
    show m.blocks.size < m.blocks.size+4 by omega,
    show m.blocks.size < m.blocks.size+5 by omega]
  rfl

theorem publish (nz : m.blocks.size ≠ 0) :
    To p (.live (tail m i k) vs (frame m q (finish m q))) (.live k vs (adopted m q)) := by
  let post := Method.padded (finish m q) 2
  let rest := Instr.barrier :: .drop :: resume m i k
  refine Arguments.block.trans ((To.leave rfl).trans ?_)
  refine To.step (u := .live (.leave :: rest) (.unit :: vs) (frame m q (finish m q))) rfl rfl ?_
  refine Method.leave.trans ?_
  refine To.step (u := .live (.drop :: resume m i k) (.unit :: vs) post) rfl rfl ?_
  refine To.step (u := .live (resume m i k) vs post) rfl rfl ?_
  refine (To.register dropB.call.key (.loc (temp m).loc)).trans ?_
  unfold post
  rw [register]
  refine Segment.one ?_ rfl
  have hdr : (adopted m q).blocks[m.blocks.size]? = some (some ((temp m).header .live)) :=
    (kept m q .live 2).1
  have phase : (adopted m q).phaseAt m.blocks.size = some .live := by
    simp [Memory.phaseAt,nz,hdr]
    rfl
  have same : (Value.loc (temp m).loc == Value.loc (temp m).loc) = true := by
    change ((m.blocks.size == m.blocks.size) && true) = true
    simp
  change [finishLocal i binding (temp m).loc k (.loc (temp m).loc :: vs) _] = _
  simp only [finishLocal,pop,Theseus.checked,phase,same,binding,Bind.bind,Except.bind,
    show (temp m).loc.block = m.blocks.size from rfl]
  rfl

theorem construct (src : Wide.Checked p l ss) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (room : m.blocks.size + 5 ≤ 2^31) :
    To p (.live (.construct l.construction adopt.key [0] :: l.initCode m k)
        (Unique.ptr q :: vs) (reserved m)) (.live k vs (adopted m q)) := by
  let value := Source.read l.initialAt "d0"
  let finishCode := tail m l.construction k
  let rest := Instr.exec (.fieldInit ptrField value) :: finishCode
  let zero := Source.info l.zeroAt .int
  refine (launch src nz rt room).trans (Arguments.seq.trans ?_)
  refine To.step (u := .live (.evalField none intField (.lit zero 0) :: rest) vs
    (frame m q (start m))) rfl rfl ?_
  refine To.step (u := .live (.eval (.lit zero 0) :: .initField zero none intField :: rest) vs
    (frame m q (start m))) rfl rfl ?_
  refine (Eval.lit _ _).trans ?_
  rw [show literal zero 0 = .num 0 by simp only [literal,zero,Source.info]; rfl]
  refine (storeTag nz rt).trans ?_
  refine To.step (u := .live (.evalField none ptrField value :: finishCode) vs
    (frame m q (tagged m))) rfl rfl ?_
  refine To.step (u := .live (.eval value :: .initField value.info none ptrField :: finishCode) vs
    (frame m q (tagged m))) rfl rfl ?_
  exact (input rt _ _ _).trans ((storePtr nz rt).trans (publish nz))

#print axioms launch
#print axioms construct
end OwnerReset.Wide.Init

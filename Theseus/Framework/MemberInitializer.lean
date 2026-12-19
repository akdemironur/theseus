import Theseus.Framework.Publication

namespace Theseus.Framework.Destination
open Library.Method Logic Logic.Indexed

variable {d : Destination} {m out : Memory} {p : Program} {arg : Arg} {fn id key cls : String}
  {e : Expr} {n : Nat} {vs stack : Stack} {k : Code} {order : List Nat}
  {i j l u : Info} {x a : Addr} {b : Block}

theorem Initializer.eval (expression : Eval p e (frame d.cls d.loc arg (d.start m)) (.ptr x)
    (frame d.cls d.loc arg (d.start m))) :
    d.Initializer p i fn arg k vs e m m x 0 :=
  expression _ _

theorem pointerInput (h : d.Reserved m) :
    d.Initializer p i fn (.pointer id x) k vs
      (.cast j "LValueToRValue" (.var l id)) m m x 0 := by
  apply Initializer.eval
  let f := Extension.call d.cls d.loc (.pointer id x)
  let q : Addr := ⟨(d.start m).blocks.size+1,0⟩
  have found : (f.apply (d.start m)).lookup id = .ok (.loc q) := by
    simp [f,Extension.call,frame,Library.Method.scope,Arg.names,Memory.lookup,List.lookup,q]
    rfl
  have input : Slot (f.apply (d.start m)) q (param (.ptr .int) (.ptr x)) 0
      (.ptr .int) .live (.ptr x) :=
    ⟨Nat.succ_ne_zero _,by simp only [q,f,Extension.call,frame,Arg.attach,Array.getElem?_push,
      Array.size_push,↓reduceIte],Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,f.runtime _ h.direct.runtime⟩
  exact eval_read (Eval.var found) input (by intro eq; cases eq)

theorem otherInput (h : d.Reserved m)
    (source : Direct (d.start m) a b cls)
    (call : FramedEffect p key a [] (d.start m) (d.start out) (.ptr x) n)
    (apart : d.root ≠ a.block) (ordinary : Object.Ordinary k)
    (ty : l.ty = .ptr (.record cls)) (room : m.blocks.size + 2 + n ≤ 2^31) :
    d.Initializer p i fn (.record id cls a) k vs
      (.call j key [.unary l "&" false (.var u id)]) m out x n := by
  let f := Extension.call d.cls d.loc (.record id cls a)
  have found : (f.apply (d.start m)).lookup id = .ok (.loc a) := by
    simp [f,Extension.call,frame,Library.Method.scope,Arg.names,Memory.lookup,List.lookup]
    rfl
  have receiver := address (p := p) (j := u) (f.direct source) found ty
  refine call.atReceiver f receiver ?_ ?_
  · have no : (Value.loc d.loc == .loc a) = false := by
      change ((d.root == a.block) && (0 == a.index)) = false
      simp [apart]
    have dest := f.direct h.direct
    have root : (f.apply (d.start m)).mostDerived (.loc d.loc) = .ok (.loc d.loc) := by
      simp [Memory.mostDerived,Memory.receiver,dest.recordAt,dest.derived,dest.element,
        Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp only [dispatchPhase,finish,resume,List.findSome?,root,Except.toOption,no,Bind.bind,
      Option.bind]
    exact ordinary _ _
  · simpa [size,f,Extension.call,Arg.cost] using room

theorem Constructor.select (source : Definition p) (layout : Layout p)
    (matchFn : source.key = fn) (matchCls : layout.owner = d.cls)
    (record : layout.record = d.record)
    (body : source.fn = ⟨fn,⟨"this",.ptr (.record d.cls),false⟩ :: arg.params,
      .void,d.source e,true⟩)
    (abi : Memory.layout p.records (p.records.length+1) d.record.fields = .ok ⟨8,8,[(0,8)]⟩)
    (field : Memory.isBaseSlot d.memberName = false)
    (explicit : (match fn.toList with | '{' :: '}' :: cs => String.ofList cs | _ => fn) = fn)
    (named : fn.isEmpty = false)
    (notMain : fn ≠ "main") (distinct : arg.distinct)
    (simple : ∀ k vs m, evalField none d.memberName e k vs m =
      .live (.eval e :: .initField e.info none d.memberName :: k) vs m) :
    d.Constructor p fn arg e :=
  ⟨by rw [← matchFn,source.found,body,matchFn],by rw [← matchCls,layout.found,record],abi,
    field,explicit,named,notMain,distinct,simple⟩

end Theseus.Framework.Destination

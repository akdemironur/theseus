import Theseus.Framework.InMethod
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

namespace InMethod
variable {p : Program} {d : Definition p} {m mid out : Memory} {ss : List Stmt}
  {a other : Addr} {b c : Block} {cls id : String} {arg : Arg} {e : Expr}
  {i j k l u : Info} {n count spent x y : Nat} {v w : Value}

theorem compareRoots {yes no : Stmt} {flag : Bool}
    (left : Direct m ⟨x,0⟩ b cls) (right : Direct m ⟨y,0⟩ c cls)
    (rootL : b.position = none) (rootR : c.position = none)
    (free : id ≠ "this") (result : i.ty = .bool) (ty : l.ty = .ptr (.record cls))
    (plan : Both p (body cls ⟨x,0⟩ (.record id cls ⟨y,0⟩) m) i
      (.cast j "LValueToRValue" (.var k "this")) (.unary l "&" false (.var u id)))
    (known : (x != y) = flag)
    (tail : InMethod d cls ⟨x,0⟩ (.record id cls ⟨y,0⟩)
      ((if flag then yes else no) :: ss) m out v n 0) :
    InMethod d cls ⟨x,0⟩ (.record id cls ⟨y,0⟩)
      (.branch (.binary i "!=" (.cast j "LValueToRValue" (.var k "this"))
        (.unary l "&" false (.var u id))) yes no :: ss) m out v n 0 := by
  have eval := roots left right rootL rootR free result ty plan
  rw [known] at eval
  exact branch eval tail

theorem addressThis (h : Direct m a b cls) (free : arg.distinct) (ty : i.ty = .ptr (.record cls)) :
    Eval p (.unary i "&" false (.unary j "*" false
      (.cast k "LValueToRValue" (.var l "this"))))
      ((branchScope cls a arg spent).apply m) (.ptr a)
      ((branchScope cls a arg spent).apply m) := by
  cases i
  cases ty
  have valid := (branchScope cls a arg spent).direct h
  let ctx := (branchScope cls a arg spent).apply m
  have nz : m.blocks.size ≠ 0 := by
    have := (Array.getElem?_eq_some_iff.mp h.present).choose
    omega
  have name : ctx.lookup "this" = .ok (.loc ⟨m.blocks.size,0⟩) := by
    cases arg <;> simp only [Arg.distinct] at free
    all_goals
      simp [ctx,branchScope,Extension.thenDo,Extension.scope,Extension.call,Extension.holes,padded,
        frame,scope,Arg.names,Memory.enter,Memory.lookup,List.findSome?,List.lookup]
      try simp [beq_eq_false_iff_ne.mpr (Ne.symm free)]
      try rfl
  have bind : ctx.blocks[m.blocks.size]? = some (some (Library.Method.self cls a)) := by
    have bound : m.blocks.size < (frame cls a arg m).blocks.size := by
      rw [frame_size]; cases arg <;> simp [Arg.cost]
    refine (Object.holes_at bound spent).trans ?_
    cases arg <;> simp [frame,Arg.attach,Array.getElem?_push]
  have load : ctx.load (.loc ⟨m.blocks.size,0⟩) = .ok (.ptr a) := by
    simp only [Memory.load,Memory.element,Memory.storageAt,nz,bind,↓reduceIte]
    rfl
  exact Object.addressOf (Eval.dereference (Eval.cast (Eval.var name) (by decide) load)
    valid.designate) valid.address

theorem addressOther (h : Direct m other c cls) (ty : i.ty = .ptr (.record cls)) :
    Eval p (.unary i "&" false (.var j id))
      ((branchScope cls a (.record id cls other) spent).apply m) (.ptr other)
      ((branchScope cls a (.record id cls other) spent).apply m) :=
  address ((branchScope cls a (.record id cls other) spent).direct h) (Library.Method.record (cls := cls) (a := a)) ty

end InMethod
end Theseus.Framework

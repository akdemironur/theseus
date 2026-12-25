import Theseus.Framework.Shift
import Theseus.Framework.TransportMemory

/-! A backwards certificate for the machine region of a relocated method.
    The empty source suffix is the only live cut. Terminals are allowed
    here because the source segment independently requires a live endpoint.
    Every other vertex checks the complete ordered successor list. -/
noncomputable section
namespace Theseus.Framework.Transport
open CoreLife (outgoing)

inductive Region (d : Shift) (p q : Program) (k : Code) : State → Prop where
  | cut : Region d p q k (.live [] vs m)
  | halt : Region d p q k (.final o)
  | step (edge : Edge d.action k p q (.live (i :: code) vs m))
      (tail : ∀ t ∈ outgoing p (.live (i :: code) vs m), Region d p q k t) :
      Region d p q k (.live (i :: code) vs m)

namespace Region
variable {d : Shift} {p q : Program} {k code : Code} {vs : Stack} {m : Memory}
  {i : Instr} {u : State}

theorem closed : Closed p (Region d p q k) := by
  intro op rest xs mem h
  cases h with | step _ tail => exact tail

theorem embeds : Embeds d.action k p q (Region d p q k) := by
  intro op rest xs mem h
  cases h with | step edge _ => exact edge

theorem one (edge : Edge d.action k p q (.live (i :: code) vs m))
    (next : outgoing p (.live (i :: code) vs m) = [u])
    (tail : Region d p q k u) :
    Region d p q k (.live (i :: code) vs m) := by
  apply step edge
  rw [next]
  simpa using tail

theorem barrier (tail : Region d p q k (.live code vs m)) :
    Region d p q k (.live (.barrier :: code) vs m) :=
  one ⟨rfl,fun _ _ => rfl⟩ rfl tail

theorem drop (tail : Region d p q k (.live code vs.tail m)) :
    Region d p q k (.live (.drop :: code) vs m) :=
  one ⟨rfl,fun _ _ => rfl⟩ rfl tail

theorem leave (none : m.actions = []) (tail : Region d p q k (.live code vs m.leave)) :
    Region d p q k (.live (.leave :: code) vs m) := by
  refine one (u := .live (.expire :: code) vs m)
    (d.action.leaveEdge p q k code vs m rfl rfl (fun _ _ => rfl)) ?_
    (one (d.action.expireEdge p q k code vs m rfl) rfl tail)
  change [State.live (cleanupCode m ++ code) vs m] = _
  rw [cleanupCode,none]
  rfl

end Region

/-! Structural closure of the restricted method region. An operand
    certificate checks edges up to a specified continuation. A successful
    arithmetic operation may return *any* value here. Its meaning and the
    exclusion of faults come exclusively from the existing source proof. -/

open Logic Logic.Indexed Library.Method

namespace Shift
private theorem info (d : Shift) (e : Expr) : (d.expr e).info = e.info := by
  cases e <;> rfl
end Shift

namespace Region
variable {d : Shift} {p q : Program} {k code : Code} {vs : Stack} {m : Memory}
  {ss : List Stmt} {s t : Stmt} {i : Info} {e : Expr} {v : Value}
  {addr dest : Addr} {b : Block} {id : String} {f : Theseus.Member}

theorem seq (tail : Region d p q k (.live (ss.map Instr.exec ++ code) vs m)) :
    Region d p q k (.live (.exec (.seq ss) :: code) vs m) := by
  refine one ⟨?_,fun _ _ => rfl⟩ rfl tail
  change [State.live ((d.stmts ss).map Instr.exec ++ (code.map d.instr ++ k)) vs
    (d.action.memory m)] = [d.action.state k (.live (ss.map Instr.exec ++ code) vs m)]
  simp only [Action.state,Shift.action,List.map_append,d.mapExec,List.append_assoc]

theorem block (tail : Region d p q k (.live (ss.map Instr.exec ++ .leave :: code) vs m.enter)) :
    Region d p q k (.live (.exec (.block ss) :: code) vs m) := by
  refine one ⟨?_,fun _ _ => rfl⟩ rfl tail
  change [State.live ((d.stmts ss).map Instr.exec ++ .leave :: (code.map d.instr ++ k))
    vs (d.action.memory m).enter] =
    [d.action.state k (.live (ss.map Instr.exec ++ .leave :: code) vs m.enter)]
  simp only [Action.state,Shift.action,List.map_append,d.mapExec,List.append_assoc]
  rfl

theorem skip (tail : Region d p q k (.live code vs m)) :
    Region d p q k (.live (.exec .skip :: code) vs m) :=
  one ⟨rfl,fun _ _ => rfl⟩ rfl tail

theorem discard (tail : Region d p q k (.live (.eval e :: .drop :: code) vs m)) :
    Region d p q k (.live (.exec (.eval e) :: code) vs m) :=
  one ⟨rfl,fun _ _ => rfl⟩ rfl tail

theorem ret (tail : Region d p q k (.live (.eval e :: .jump .ret :: code) vs m)) :
    Region d p q k (.live (.exec (.ret (some e)) :: code) vs m) :=
  one ⟨rfl,fun _ _ => rfl⟩ rfl tail

theorem branch (tail : Region d p q k
    (.live (.eval e :: .choose e.info [.exec s] [.exec t] :: code) vs m)) :
    Region d p q k (.live (.exec (.branch e s t) :: code) vs m) := by
  refine one ⟨?_,fun _ _ => rfl⟩ rfl tail
  change [State.live (.eval (d.expr e) ::
    .choose (d.expr e).info [.exec (d.stmt s)] [.exec (d.stmt t)] ::
      (code.map d.instr ++ k)) vs (d.action.memory m)] = _
  rw [d.info]
  rfl

theorem choose (yes : Region d p q k (.live (.exec s :: code) vs m))
    (no : Region d p q k (.live (.exec t :: code) vs m)) :
    Region d p q k (.live (.choose i [.exec s] [.exec t] :: code) (v :: vs) m) := by
  refine one (u := selectCode i [.exec s] [.exec t] code (v :: vs) m)
    ⟨?_,fun _ _ => rfl⟩ rfl ?_
  · change [selectCode i [.exec (d.stmt s)] [.exec (d.stmt t)]
      (code.map d.instr ++ k) (v :: vs) (d.action.memory m)] =
      [d.action.state k (selectCode i [.exec s] [.exec t] code (v :: vs) m)]
    simp only [selectCode]
    cases truth v with
    | ok result => cases result <;> rfl
    | error err => cases err <;> rfl
  · simp only [selectCode]
    cases truth v with
    | ok result => cases result; exact no; exact yes
    | error err => cases err <;> exact .halt

theorem delete (tail : Region d p q k (.live (.eval e :: .free i false :: code) vs m)) :
    Region d p q k (.live (.eval (.deleteObj i false e) :: code) vs m) :=
  one ⟨rfl,fun _ _ => rfl⟩ rfl tail

private theorem load (ok : m.load v = .ok w)
    (tail : Region d p q k (.live code (w :: vs) m)) :
    Region d p q k (.live (.cast i "LValueToRValue" :: code) (v :: vs) m) := by
  refine one (d.action.loadEdge p q k code vs m v rfl) ?_ tail
  change [applyCast i "LValueToRValue" code (v :: vs) m] = _
  simp only [applyCast,pop,castValue,Bind.bind,Except.bind,ok,
    show ("LValueToRValue" == "MaterializeTemporaryExpr") = false from rfl,
    Bool.false_eq_true,↓reduceIte]
  rfl

/-- A pure operand whose machine steps all commute with relocation. -/
def Reads (d : Shift) (p q : Program) (k : Code) (m : Memory) (e : Expr) (v : Value) :=
  ∀ code vs, Region d p q k (.live code (v :: vs) m) →
    Region d p q k (.live (.eval e :: code) vs m)

theorem Reads.lit {n : Int} : Reads d p q k m (.lit i n) (literal i n) :=
  fun _ _ tail => one ⟨rfl,fun _ _ => rfl⟩ rfl tail

theorem Reads.cast (arg : Reads d p q k m e v) (ok : m.load v = .ok w) :
    Reads d p q k m (.cast i "LValueToRValue" e) w :=
  fun _ _ tail => one ⟨rfl,fun _ _ => rfl⟩ rfl (arg _ _ (load ok tail))

theorem Reads.var (ok : m.lookup id = .ok v) : Reads d p q k m (.var i id) v := by
  intro code vs tail
  refine one ⟨?_,fun _ _ => rfl⟩ ?_ tail
  · change [readVar i id (code.map d.instr ++ k) vs (d.action.memory m)] =
      [d.action.state k (readVar i id code vs m)]
    simp only [readVar,d.action.lookup,ok,Bind.bind,Except.bind]
    rfl
  · change [readVar i id code vs m] = _
    simp only [readVar,ok,Bind.bind,Except.bind]
    rfl

theorem Reads.field {j l r : Info}
    (h : Direct m addr b d.owner)
    (found : b.fields.find? (·.id == id) = some f) (bound : f.binding = some dest) :
    Reads d p q k (Library.Method.body d.owner addr .none m)
      (.member i (.unary j "*" false (.cast l "LValueToRValue" (.var r "this"))) id)
      (.loc dest) := by
  let store := Library.Method.body d.owner addr .none m
  have direct : Direct store addr b d.action.owner := h.inside
  obtain ⟨_,name,read⟩ := Library.Method.receiver (cls := d.owner) (a := addr)
    (m := m) (arg := .none) trivial (by
      have := (Array.getElem?_eq_some_iff.mp h.present).choose
      omega)
  intro code vs tail
  have member : Region d p q k (.live (.field i id :: code) (.loc addr :: vs) store) := by
    refine one (d.action.memberEdge p q k code vs direct found bound rfl) ?_ tail
    change [readField i id code (.loc addr :: vs) store] = _
    simp only [readField,pop,Bind.bind,Except.bind,direct.member found bound]
    rfl
  have deref : Region d p q k
      (.live (.unary j "*" false :: .field i id :: code) (.ptr addr :: vs) store) := by
    refine one (d.action.derefEdge p q k _ vs direct rfl) ?_ member
    change [applyUnary j "*" false (.field i id :: code) (.ptr addr :: vs) store] = _
    simp only [applyUnary,pop,unaryOp,Bind.bind,Except.bind,direct.designate]
    rfl
  have rhs := (Reads.var (d := d) (p := p) (q := q) (k := k) (i := r) name).cast (i := l) read
  exact one ⟨rfl,fun _ _ => rfl⟩ rfl
    (one ⟨rfl,fun _ _ => rfl⟩ rfl (rhs _ _ deref))

variable {rev : Bool} {op : String} {x y : Int} {left right : Expr}

private theorem arithmetic (scalar : isAssign op = false) (regular : (op == ",") = false)
    (tail : ∀ w, Region d p q k (.live code (w :: vs) m)) :
    Region d p q k
      (.live (.binary i op rev :: code) (.num x :: .num y :: vs) m) := by
  refine one (u := applyBinary i op rev code (.num x :: .num y :: vs) m)
    ⟨?_,fun _ _ => rfl⟩ rfl ?_
  · change [applyBinary i op rev (code.map d.instr ++ k) (.num x :: .num y :: vs)
      (d.action.memory m)] =
      [d.action.state k (applyBinary i op rev code (.num x :: .num y :: vs) m)]
    cases rev <;>
      simp only [applyBinary,operands,Bool.false_eq_true,↓reduceIte,binaryOp,scalar,
        binaryValue,regular,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · cases integerOp i.ty op y x with
      | ok => rfl
      | error err => cases err <;> rfl
    · cases integerOp i.ty op x y with
      | ok => rfl
      | error err => cases err <;> rfl
  · cases rev <;>
      simp only [applyBinary,operands,Bool.false_eq_true,↓reduceIte,binaryOp,scalar,
        binaryValue,regular,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · cases integerOp i.ty op y x with
      | ok => exact tail _
      | error err => cases err <;> exact .halt
    · cases integerOp i.ty op x y with
      | ok => exact tail _
      | error err => cases err <;> exact .halt

/-- The schedule is verified against the native successor function,
    separately at the source and the mapped site. An extra scalar or
    call-tree alternative prevents application of the rule. -/
def Both (p : Program) (i : Info) (op : String) (l r : Expr) : Prop :=
  ∀ k vs m, outgoing p (.live (.eval (.binary i op l r) :: k) vs m) =
    [.live (.eval l :: .eval r :: .binary i op false :: k) vs m,
     .live (.eval r :: .eval l :: .binary i op true :: k) vs m]

theorem numeric (scalar : isAssign op = false) (regular : (op == ",") = false)
    (source : Both p i op left right) (target : Both q i op (d.expr left) (d.expr right))
    (l : Reads d p q k m left (.num x)) (r : Reads d p q k m right (.num y))
    (tail : ∀ w, Region d p q k (.live code (w :: vs) m)) :
    Region d p q k (.live (.eval (.binary i op left right) :: code) vs m) := by
  refine step ⟨?_,fun _ _ => rfl⟩ ?_
  · change outgoing q (.live (.eval (.binary i op (d.expr left) (d.expr right)) ::
      (code.map d.instr ++ k)) vs (d.action.memory m)) = _
    rw [target,source]
    rfl
  · rw [source]
    intro t mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact l _ _ (r _ _ (arithmetic scalar regular tail))
    · exact r _ _ (l _ _ (arithmetic scalar regular tail))

def RightFirst (p : Program) (i : Info) (l r : Expr) : Prop :=
  ∀ k vs m, outgoing p (.live (.eval (.binary i "=" l r) :: k) vs m) =
    [.live (.eval r :: .eval l :: .binary i "=" true :: k) vs m]

theorem assign (source : RightFirst p i left right)
    (target : RightFirst q i (d.expr left) (d.expr right))
    (tail : Region d p q k
      (.live (.eval right :: .eval left :: .binary i "=" true :: code) vs m)) :
    Region d p q k (.live (.eval (.binary i "=" left right) :: code) vs m) := by
  refine one ⟨?_,fun _ _ => rfl⟩ (source code vs m) tail
  change outgoing q (.live (.eval (.binary i "=" (d.expr left) (d.expr right)) ::
    (code.map d.instr ++ k)) vs (d.action.memory m)) = _
  rw [target,source]
  rfl

theorem store {g : Nat} {ty : Ty} {w : Value} (h : Slot m addr b g ty .live v)
    (tail : Region d p q k (.live code (.loc addr :: vs) (put m addr b w))) :
    Region d p q k (.live (.binary i "=" true :: code) (.loc addr :: w :: vs) m) := by
  refine one (d.action.storeEdge p q k code vs w h rfl) ?_ tail
  change [applyBinary i "=" true code (.loc addr :: w :: vs) m] = _
  simp [applyBinary,operands,binaryOp,show isAssign "=" = true from rfl,h.modifiable,h.write,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem jump {out : Code} (source : unwind .ret code = out)
    (target : unwind .ret (code.map d.instr ++ k) = out.map d.instr ++ k)
    (tail : Region d p q k (.live out vs m)) :
    Region d p q k (.live (.jump .ret :: code) vs m) := by
  refine one ⟨?_,fun _ _ => rfl⟩ ?_ tail
  · change [State.live (unwind .ret (code.map d.instr ++ k)) vs (d.action.memory m)] =
      [d.action.state k (.live (unwind .ret code) vs m)]
    rw [target,source]
    rfl
  · change [State.live (unwind .ret code) vs m] = _
    rw [source]

end Region

end Theseus.Framework.Transport

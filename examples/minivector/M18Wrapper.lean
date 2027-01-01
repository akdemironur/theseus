import M17Push

/-! The selected wrapper receives its parameter by reference. The nested
at(0) call retires two scalar slots. Either argument of push_back may be
evaluated first, so we justify the receiver address on both sides of at. -/
namespace Theseus.Library.Mini.Self
open Logic Logic.Indexed

def pushInfo : Info := ⟨.void,.prvalue,"self_push.cpp:4:5"⟩
private def vector (pos : String) := Expr.var ⟨ty,.lvalue,pos⟩ "d0"
private def receiver := Expr.unary ⟨.ptr ty,.prvalue,"self_push.cpp:4:5"⟩ "&" false
  (vector "self_push.cpp:4:5")
private def reader := Expr.unary ⟨.ptr ty,.prvalue,"self_push.cpp:4:17"⟩ "&" false
  (.cast ⟨ty,.lvalue,"self_push.cpp:4:17"⟩ "NoOp" (vector "self_push.cpp:4:17"))
private def zero := Expr.lit ⟨.int,.prvalue,"self_push.cpp:4:22"⟩ 0
private def readInfo : Info := ⟨trackedTy,.lvalue,"self_push.cpp:4:17"⟩
private def firstItem := Expr.call readInfo atName [reader,zero]
private def call := Expr.call pushInfo pushName [receiver,firstItem]
private def body := Stmt.block [.eval call]

private theorem selected :
    App.program.funcs.find? (·.name == App.symbol) =
      some ⟨App.symbol,[⟨"d0",ty,true⟩],.void,body,false⟩ := rfl

private def bound (m : Memory) (s : Site) : Memory :=
  ⟨m.blocks,{ names := [("d0",s.loc)] } :: m.scopes⟩

def inner (m : Memory) (s : Site) := Method.padded (bound m s).enter 2
def tail (k : Code) : Code := .drop :: .leave :: .endCall App.symbol .void :: k
def close (m out : Memory) : Memory := ⟨out.blocks,m.scopes⟩

variable {m out : Memory} {s : Site} {q : State} {x : Item} {j : Nat}
  {p : Program} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat} {ex : ExceptionObject}

theorem inner_size (m : Memory) (s : Site) :
    (inner m s).blocks.size = m.blocks.size + 2 := Object.holes_size m.blocks 2

theorem inner_prior (lt : j < m.blocks.size) :
    (inner m s).blocks[j]? = m.blocks[j]? := Object.holes_at lt 2

theorem inner_runtime (rt : m.constantFloor = none) : (inner m s).constantFloor = none := rt

theorem inner_holes (lo : m.blocks.size ≤ j) (hi : j < (inner m s).blocks.size) :
    (inner m s).blocks[j]? = some none := by
  rw [inner_size] at hi
  rcases (show j = m.blocks.size ∨ j = m.blocks.size + 1 by omega) with rfl|rfl <;>
    simp only [inner,Method.padded,bound,Memory.enter,Object.holes,Array.getElem?_push,Array.size_push,ite_true,ite_false,Nat.ne_add_one]

theorem ordinary_tail (h : Object.Ordinary k) : Object.Ordinary (tail k) :=
  fun a v => h a v

theorem safe_tail (h : escapesCleanup ex k = false) : escapesCleanup ex (tail k) = false := h

private theorem scopes (sc : out.scopes = (inner m s).scopes) :
    out.actions = [] ∧ out.leave.actions = [] ∧ out.leave.leave = close m out := by
  rcases out with ⟨bs,rest⟩
  change rest = _ at sc
  subst rest
  exact ⟨rfl,rfl,rfl⟩

theorem normal (sc : out.scopes = (inner m s).scopes) :
    To p (.live (tail k) (.unit :: vs) out) (.live k (.unit :: vs) (close m out)) := by
  obtain ⟨a,b,back⟩ := scopes sc
  rw [← back]
  refine To.step (u := .live (.leave :: .endCall App.symbol .void :: k) vs out) rfl rfl
    ((To.leave a).trans ?_)
  exact To.step (u := .live (.leave :: k) (.unit :: vs) out.leave) rfl rfl (To.leave b)

theorem unwind (sc : out.scopes = (inner m s).scopes) :
    To p (.live (.propagate ex :: tail k) vs out)
      (.live (.propagate ex :: k) vs (close m out)) := by
  obtain ⟨a,b,back⟩ := scopes sc
  rw [← back]
  exact (Arguments.propagate (rest := .endCall App.symbol .void :: k) rfl a).trans
    (Arguments.propagate rfl b)

private theorem beginCall (h : Ready m s q)
    (hd : gather order stack = ([.loc s.loc],vs)) :
    To App.program (.live (.invoke i App.symbol order :: k) stack m)
      (.live (.eval call :: tail k) vs (bound m s).enter) := by
  refine To.step (u := .live (.exec body :: .endCall App.symbol .void :: k) vs (bound m s)) ?_ rfl
    (To.step (u := .live (.exec (.eval call) :: .leave :: .endCall App.symbol .void :: k)
      vs (bound m s).enter) rfl rfl (Segment.one rfl rfl))
  have element : m.enter.element s.loc = .ok (s.header .live) :=
    h.layout.vector.direct.element
  have runtime : m.inConstant = false := by simp [Memory.inConstant,h.runtime]
  have plain : isVirtual App.symbol = false := rfl
  have free : isMethod App.program App.symbol = false := rfl
  change [(dispatch App.program (.invoke i App.symbol order) k stack m).2] = _
  simp [dispatch,plain,invoke,hd,free,enterFunction,selected,runtime,
    List.foldlM,bindParam,Memory.bind,element,checked,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

private theorem read (h : Ready m s q) (first : q.Borrow 0 x)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) :
    To App.program (.live (.eval firstItem :: k) vs (bound m s).enter)
      (.live k (.loc x.loc :: vs) (inner m s)) := by
  have live : Ready (bound m s).enter s q := h.extend (fun _ _ => rfl) h.runtime
  have addr : Eval App.program reader (bound m s).enter (.ptr s.loc) (bound m s).enter :=
    Object.addressOf (Eval.cast (Eval.var rfl) (by decide) rfl) live.layout.vector.direct.address
  have idx : Eval App.program zero (bound m s).enter (.num 0) (bound m s).enter := Eval.lit
  exact Arguments.call2 (C := fun u => To App.program u (.live k (.loc x.loc :: vs) (inner m s)))
    (i := readInfo) (f := atName)
    (fun _ _ a b => a.trans b) (Segment.next (w := []) (v := []) (fun _ _ => rfl))
    addr idx (fun ord args argsOk => access rfl live first readInfo ord args vs k argsOk ordinary room)

theorem enter {t : Theseus.State} {w : List RollbackTrace.Event}
    (h : Ready m s q) (first : q.Borrow 0 x) (hd : gather order stack = ([.loc s.loc],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31)
    (push : ∀ order' stack', gather order' stack' = ([.ptr s.loc,.loc x.loc],vs) →
      Segment App.program (.live (.invoke pushInfo pushName order' :: tail k) stack' (inner m s)) t w) :
    Segment App.program (.live (.invoke i App.symbol order :: k) stack m) t w := by
  have before : Ready (bound m s).enter s q := h.extend (fun _ _ => rfl) h.runtime
  have after : Ready (inner m s) s q :=
    h.extend (fun _ lt => inner_prior lt) (inner_runtime h.runtime)
  have left : Eval App.program receiver (bound m s).enter (.ptr s.loc) (bound m s).enter :=
    Object.addressOf (Eval.var rfl) before.layout.vector.direct.address
  have later : Eval App.program receiver (inner m s) (.ptr s.loc) (inner m s) :=
    Object.addressOf (Eval.var rfl) after.layout.vector.direct.address
  have all : ∀ (xs : List (Expr × Nat)), xs.Perm [receiver,firstItem].zipIdx →
      Segment App.program (.live (callCode pushInfo pushName xs ++ tail k)
        vs (bound m s).enter) t w := by
    intro xs perm
    have mem := mem_permutations_iff.mpr perm
    change xs ∈ [[(receiver,0),(firstItem,1)],[(firstItem,1),(receiver,0)]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (left _ _).trans ((read (k := .invoke pushInfo pushName [0,1] :: tail k)
        h first (fun a v => ordinary a v) room).trans
        (push [0,1] (.loc x.loc :: .ptr s.loc :: vs) rfl))
    · exact (read (k := .eval receiver :: .invoke pushInfo pushName [1,0] :: tail k)
        h first (fun a v => ordinary a v) room).trans ((later _ _).trans
        (push [1,0] (.ptr s.loc :: .loc x.loc :: vs) rfl))
  refine (beginCall h hd).trans ?_
  apply Segment.next (w := []) (v := w) (fun _ _ => rfl)
  intro u step
  cases step with
  | call => exact all _ (.refl _)
  | callOrder _ perm => exact all _ perm.1

end Theseus.Library.Mini.Self

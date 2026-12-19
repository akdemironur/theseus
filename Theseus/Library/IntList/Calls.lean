import Theseus.Library.IntList.Access
import Theseus.Logic.Changes

/-! Enter a linked method under the caller's dispatch phase. The
observer and unsuccessful pop both preserve the entire old store. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

def exitCode (fn : String) (result : Ty) (k : Code) (safe := true) : Code :=
  .leave :: .endCall fn result :: (if safe then .barrier :: k else k)

variable {p : Program} {m : Memory} {s : Site} {xs : List Node} {a : Addr}
  {arg : Method.Arg} {i : Info} {fn : String} {ss : List Stmt} {result : Ty}
  {order : List Nat} {stack vs : Stack} {k : Code} {v : Value} {n : Nat}
  {phase : Phase} {safe : Bool}

theorem start (h : Ready m s xs phase) (ok : phase = .live ∨ phase = .destroying)
    (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,Source.receiver :: arg.params,result,.seq [.block ss],safe⟩)
    (hd : gather order stack = (.ptr s.loc :: arg.values,vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + arg.cost ≤ 2^31) (valid : arg.valid m) :
    To p (.live (.invoke i fn order :: k) stack m)
      (.live (ss.map Instr.exec ++ exitCode fn result k safe) vs (localMem s arg m)) := by
  have active := h.layout.active ok
  refine (Method.enter_checked (arg := arg) (cls := cls) (code := .seq [.block ss])
    plain defn dispatch h.runtime space valid active.mostDerived active.checkCall active.recordName hd).trans ?_
  exact Arguments.seq.trans Arguments.block

theorem barrier :
    To p (.live (.barrier :: k) vs m) (.live k vs m) := Segment.one rfl rfl

theorem finish :
    To p (.live (.jump .ret :: exitCode fn result k) (v :: vs) (localMem s arg m))
      (.live k (v :: vs) (Method.padded m arg.cost)) := by
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs) (Method.frame cls s.loc arg m))
    rfl rfl ?_
  exact Method.leave.trans barrier

theorem finish_void (notMain : fn ≠ "main") :
    To p (.live (.endCall fn .void :: .barrier :: k) vs
        (Method.padded (Method.frame cls s.loc .none m) n))
      (.live k (.unit :: vs) (Method.padded m (n+1))) := by
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs)
    (Method.padded (Method.frame cls s.loc .none m) n)) ?_ rfl ?_
  · change [fallthrough fn .void (.barrier :: k) vs _] = _
    simp [fallthrough,notMain]; rfl
  exact (Method.leave_padded rfl n).trans barrier

theorem empty (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i emptyName order :: k) stack m)
      (.live k (boolean xs.isEmpty :: vs) (Method.padded m 1)) := by
  refine (start (arg := .none) (ss := Source.emptyBody) (result := .bool) (safe := true)
    h (.inl rfl) rfl (Source.empty_def link) hd dispatch space trivial).trans ?_
  have inside := h.inside (arg := .none) (.inl rfl) trivial
  have ready : Ready (localMem s .none m) s xs :=
    h.transport (fun j mem => Method.prior (h.layout.owned mem)) (Method.runtime h.runtime)
  exact (Arguments.ret (ready.chain.null_eq g.frame inside "15:40" "15:48")).trans finish

theorem pop_start (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (hd : gather order stack = ([.ptr s.loc,.loc a],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 1 ≤ 2^31) (valid : ∃ b, m.element a = .ok b) :
    To p (.live (.invoke i popName order :: k) stack m)
      (.live (.choose Source.popTest.info [.exec (.block [Source.popFail])] [.exec .skip] ::
        Source.popSuccess.map Instr.exec ++ exitCode popName .bool k)
        (boolean xs.isEmpty :: vs) (localMem s (.ref "d6" a) m)) := by
  refine (start (arg := .ref "d6" a) (ss := Source.popBody) (result := .bool) (safe := true)
    h (.inl rfl) rfl (Source.pop_def link) hd dispatch space valid).trans ?_
  have ctx := h.inside (arg := .ref "d6" a) (.inl rfl) (by change "d6" ≠ "this"; decide)
  have ready : Ready (localMem s (.ref "d6" a) m) s xs :=
    h.transport (fun j mem => Method.prior (h.layout.owned mem)) (Method.runtime h.runtime)
  exact To.step rfl rfl (ready.chain.null_eq (p := p) g.frame ctx "20:9" "20:17" _ _)

theorem pop_empty (link : Header.Linked library p) (h : Ready m s []) (g : Guarded m)
    (hd : gather order stack = ([.ptr s.loc,.loc a],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 1 ≤ 2^31) (valid : ∃ b, m.element a = .ok b) :
    To p (.live (.invoke i popName order :: k) stack m)
      (.live k (boolean false :: vs) (Method.padded m 1)) := by
  refine (pop_start link h g hd dispatch space valid).trans ?_
  let mem := localMem s (.ref "d6" a) m
  let cont := Source.popSuccess.map Instr.exec ++ exitCode popName .bool k
  refine To.step (u := .live (.exec (.block [Source.popFail]) :: cont) vs mem) rfl rfl ?_
  refine Arguments.block.trans ((Arguments.ret Eval.lit).trans ?_)
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .jump .ret :: .endCall popName .bool :: .barrier :: k)
      (boolean false :: vs) mem) rfl rfl ?_
  refine (Arguments.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (boolean false :: vs)
      (Method.frame cls s.loc (.ref "d6" a) m)) rfl rfl ?_
  exact Method.leave.trans barrier

end Theseus.Library.IntList

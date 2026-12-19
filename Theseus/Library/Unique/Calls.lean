import Theseus.Library.Unique.Access
import Theseus.Logic.Changes

/-! Start and finish a noexcept method, and derive exact effects for an
observer, an explicit ownership transfer, and replacement of a pointee. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

def set (m : Memory) (s : Site) (q r : Point) := put m s.field (s.image q) (ptr r)

def dispose (m : Memory) : Point → Memory
  | none => m
  | some j => Dynamic.released m j

def releaseMem (m : Memory) (s : Site) (q : Point) := Method.padded (set m s q none) 2
def resetMem (m : Memory) (s : Site) (q r : Point) :=
  Method.padded (set (dispose m q) s q r) 2

def exitCode (fn : String) (result : Ty) (k : Code) : Code :=
  .leave :: .endCall fn result :: .barrier :: k

variable {p : Program} {m out : Memory} {s : Site} {q r : Point}
  {arg : Method.Arg} {i : Info} {fn : String} {ss : List Stmt} {result : Ty}
  {order : List Nat} {stack vs : Stack} {k : Code} {v : Value} {n : Nat}

theorem start (h : Ready m s q) (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,Source.receiver :: arg.params,result,.seq [.block ss],true⟩)
    (hd : gather order stack = (.ptr s.loc :: arg.values,vs))
    (phase : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + arg.cost ≤ 2^31) (valid : arg.valid m) :
    To p (.live (.invoke i fn order :: k) stack m)
      (.live (ss.map Instr.exec ++ exitCode fn result k) vs (localMem s arg m)) := by
  have a := h.layout.active
  refine (Method.enter_checked (arg := arg) (cls := cls) (code := .seq [.block ss])
    plain defn phase h.runtime space valid a.mostDerived a.checkCall a.recordName hd).trans ?_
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

theorem finish_padded (one : arg.cost = 1) :
    To p (.live (.jump .ret :: .endCall fn result :: .barrier :: k) (v :: vs)
        (Method.padded (Method.frame cls s.loc arg m) n))
      (.live k (v :: vs) (Method.padded m (n+1))) := by
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (Method.padded (Method.frame cls s.loc arg m) n)) rfl rfl ?_
  exact (Method.leave_padded one n).trans barrier

theorem finish_void (notMain : fn ≠ "main") :
    To p (.live (exitCode fn .void k) vs (localMem s arg m))
      (.live k (.unit :: vs) (Method.padded m arg.cost)) := by
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs)
    (Method.frame cls s.loc arg m)) ?_ rfl ?_
  · change [fallthrough fn .void (.barrier :: k) vs (Method.frame cls s.loc arg m)] = _
    simp [fallthrough,notMain]
    rfl
  exact Method.leave.trans barrier

theorem post_of_changes {W : Nat → Prop} (h : Changes m out n W) :
    Post m out n W none :=
  ⟨h.scopes,h.size,fun j lt nw _ => h.same j lt nw,h.retired,
    (fun _ eq => by cases eq),fun j b _ hb => h.shape j b hb⟩

theorem get_post (m : Memory) : Post m (Method.padded m 1) 1 (fun _ => False) none :=
  post_of_changes (Changes.holes _ _ _)

theorem release_post (h : Ready m s q) :
    Post m (releaseMem m s q) 2 (· = s.member) none :=
  post_of_changes ((Changes.write (W := (· = s.member)) h.cell (ptr none) rfl).trans
    (Changes.holes _ _ _))

theorem get (link : Header.Linked library p) (h : Ready m s q)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (phase : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i getName order :: k) stack m)
      (.live k (ptr q :: vs) (Method.padded m 1)) := by
  refine (start (arg := .none) (ss := Source.getBody) (result := .ptr .int) h rfl
    (Source.get_def link) hd phase space trivial).trans ?_
  have inside := h.inside (arg := .none) trivial
  exact (Arguments.ret (inside.read "15:38")).trans finish

end Theseus.Library.Unique

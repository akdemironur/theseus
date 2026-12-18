import Theseus.LifetimeProtocol
import Theseus.LifetimeCall
import Theseus.LifetimeEffects
import Theseus.LifetimeStorage
import Theseus.UnwindBoundary

namespace Theseus.Lifetime

def throwStmt : Stmt :=
  .eval (.raise ⟨.void, .prvalue, "throw"⟩ (some (.lit ⟨.int, .prvalue, "1"⟩ 1)))

def dbody (e : Effect) (escape : Bool) : Stmt :=
  .seq [effects e, if escape then throwStmt else .skip]

open RollbackTrace

/-- Forward simulation, presented by its finite derivation to a final
state. The Boolean records whether cleanup has started. Only adoption
adds member debts. A root may instead start normal lexical destruction.
A new escaping throw is the only early stop. -/
inductive Safe (p : Program) : Bool → Queue → State → Prop where
  | done : Safe p true [] (.final (.normal 0))
  | silent : Protect q s → Step p .fixed s t → Single s → Quiet s t →
      Safe p phase q t → Safe p phase q s
  | adopt : Pending m q → Heap m → x.block.storage = .member → Transfer m x t →
      Step p .fixed (.live (.initField i dest f :: k) vs m) t → Single (.live (.initField i dest f :: k) vs m) →
      observe (.live (.initField i dest f :: k) vs m) t = [.adopted x.ticket] →
      Safe p false (x :: q) t → Safe p false q (.live (.initField i dest f :: k) vs m)
  | publish : Pending m q → Heap m → x.block.storage = .auto →
      (∃ b, m.blocks[x.addr.block]? = some (some b) ∧ b.phase = .constructing ∧
        x.block = {b with phase := .live, scalarPrefix := none}) →
      Step p .fixed (.live (.register x.dtor (.loc x.addr) :: k) vs m) t →
      (∃ tail vs' out, Path p (fun _ => True) t [] (.live (x.ticket.instr :: tail) vs' out)) →
      Safe p true (x :: q) t → Safe p false q (.live (.register x.dtor (.loc x.addr) :: k) vs m)
  | fail : Pending m q → Heap m →
      (∃ a : Addr, ∃ b fn d tail,
        k = .drop :: .endCall fn .void :: .drop :: .register d (.loc a) :: tail ∧
        m.blocks[a.block]? = some (some b) ∧ b.phase = .constructing) →
      Step p .fixed (.live (.throwValue i .int :: k) vs m) (.live (.propagate ex :: k) rest out) →
      Safe p true q (.live (.propagate ex :: k) rest out) →
      Safe p false q (.live (.throwValue i .int :: k) vs m)
  | enter : Pending m (x :: q) → Heap m →
      Step p .fixed (.live (x.ticket.instr :: k) vs m) t →
      observe (.live (x.ticket.instr :: k) vs m) t = [.entered x.ticket] →
      (∃ k' vs' out, t = .live k' vs' out ∧
        out.blocks[x.addr.block]? = some (some {x.block with phase := .destroying})) →
      Safe p true q t → Safe p true (x :: q) (.live (x.ticket.instr :: k) vs m)
  | escape : Pending m q → Heap m →
      (∃ x : Debt, ∃ tail, k = .drop :: .endCall x.dtor .void :: .drop ::
          .destroyMembers (.loc x.addr) :: tail ∧
        m.blocks[x.addr.block]? = some (some {x.block with phase := .destroying}) ∧
        (∃ n e, p.funcs.find? (·.name == x.dtor) = some (method x.dtor n (dbody e true))) ∧
        ∀ ex, EscapesCleanup ex tail) →
      Step p .fixed (.live (.throwValue i .int :: k) vs m) (.final abort) →
      Safe p true q (.live (.throwValue i .int :: k) vs m)

structure Describes (p : Program) (allow : Bool) (x : Debt) : Prop where
  func : ∃ n e escape, x.block.ty = some (.record n) ∧ (escape = true → allow = true) ∧
    p.funcs.find? (·.name == x.dtor) = some (method x.dtor n (dbody e escape))
  ordinary : p.funcs.any (fun f => f.name == x.dtor && f.nonThrowing) = false
  named : (x.dtor == "main") = false
  plain : x.block.elements = none
  single : x.block.arraySite = none
  due : x.block.owedAt = none

structure World (p : Program) (g : Addr) (m : Memory) (q : Queue) : Prop where
  shared : Shared g m
  lookup : m.lookup "g" = .ok (.loc g)
  runtime : m.inConstant = false
  helperFn : p.funcs.find? (·.name == helper.name) = some helper
  pending : Pending m q
  apart : g.block ∉ ids q
  heap : Heap m

def Armed (allow : Bool) (k : Code) := allow = true → ∀ ex, EscapesCleanup ex k

structure Shift (g : Addr) (m out : Memory) (q : Queue) : Prop where
  keep : ∀ j, j ≠ g.block → j ∉ ids q → ∀ b, m.blocks[j]? = some (some b) →
    out.blocks[j]? = some (some b)
  scopes : out.scopes = m.scopes
  grows : m.blocks.size ≤ out.blocks.size
  bound : out.blocks.size ≤ m.blocks.size + 2 * q.length

variable {p : Program} {g : Addr} {m out : Memory} {q : Queue} {s t : State} {b : Bool}

theorem Safe.before (h : Path p (fun u => Protect q u ∧ Plain u) s [] t) (tail : Safe p b q t) :
    Safe p b q s := by
  generalize eq : ([] : List RollbackTrace.Event) = v at h
  induction h with
  | refl => exact tail
  | cons a st d _ ih =>
    obtain ⟨empty, next⟩ := List.append_eq_nil_iff.mp eq.symm
    exact .silent a.1 st d (a.2 _ empty) (ih tail next.symm)

theorem Pending.protect (h : Pending m q) (heap : Heap m) {k : Code} {vs : Stack} :
    Protect q (.live k vs m) := ⟨_, _, _, rfl, h, heap⟩

theorem World.protect (w : World p g m q) {k : Code} {vs : Stack} :
    Protect q (.live k vs m) := w.pending.protect w.heap

theorem Pending.preserve (h : Pending m q)
    (keep : ∀ x ∈ q, out.blocks[x.addr.block]? = some (some x.block)) : Pending out q :=
  ⟨h.distinct, h.valid, keep⟩

theorem Pending.tail {x : Debt} (h : Pending m (x :: q)) : Pending m q :=
  ⟨(List.nodup_cons.mp h.distinct).2, fun y hy => h.valid y (.tail _ hy),
    fun y hy => h.get y (.tail _ hy)⟩

theorem mem_id {x : Debt} (h : x ∈ q) : x.addr.block ∈ ids q := List.mem_map_of_mem h

end Theseus.Lifetime

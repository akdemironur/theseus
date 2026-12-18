import Theseus.CoreExit
import Theseus.OwnedRead

/-! The saved address follows the entire old, by-value field path to
a new scalar. Intervening attempts and computations can change values,
generations, phases and reference bindings. -/

namespace Theseus.Owned
open Lifetime

variable {m : Memory} {i j : Nat} {r : Ledger.Root}

theorem Route.leaf (h : Route m i fs j t) :
    ∃ x, m.blocks[j]? = some (some x) ∧ x.scalarPrefix = none ∧ x.ty = some t := by
  induction h with
  | here slot _ plain ty => exact ⟨_,slot,plain,ty⟩
  | via _ _ _ _ _ _ ih => exact ih

/-- Use the very same list of field IDs, including at repeated types. -/
theorem Route.select (h : Route m i fs j t) (ro : Roster m r) (fm : Forest m)
    (pres : r.Present m) (live : r.phase = .live) (path : Contained m r.ticket.addr.block i) :
    (fs.map Member.id).foldlM m.member (.loc ⟨i,0⟩) = .ok (.loc ⟨j,0⟩) := by
  induction h with
  | here => rfl
  | @via f _ _ _ _ _ a hb tr mem ref bind _ ih =>
    obtain ⟨_,_,eq,ix,_⟩ := (fm _ _ hb tr).children _ mem ref
    rw [bind] at eq
    cases eq
    have tail := ih (extend path (.field hb ⟨_,mem,_,bind,ref,rfl⟩ .self))
    have same : (⟨a.block,0⟩ : Addr) = a := by rw [← ix]
    rw [List.map_cons,List.foldlM_cons,ro.member fm pres live path hb mem bind]
    rw [same] at tail
    exact tail

end Theseus.Owned

namespace Theseus.CoreLife
open Ledger Memory

variable {p : Program} {s t : State} {w v : List Event}
  {m n : Memory} {k l : Code} {vs us : Stack} {i : Info} {key : ClassKey}
  {fs : List Member} {j : Nat}

private theorem layouts (h : Accepted p) (prior : Walk p .all (initial p) w s)
    (part : Walk p .all s v t) :
    ∀ {k vs m l us n}, s = .live k vs m → t = .live l us n → Owned.Layout m n := by
  induction part generalizing w with
  | refl =>
    rintro _ _ _ _ _ _ rfl e
    cases e
    exact .refl _
  | @cons s mid v t st tail ih =>
    rintro _ _ _ _ _ _ rfl last
    cases mid with
    | final =>
      cases tail with
      | refl => contradiction
      | cons st _ => cases st
    | live =>
      obtain ⟨_,_,each⟩ := h.safety prior
      obtain ⟨_,edge,_⟩ := each _ st
      exact (edge.layout _ _ _ _ _ _ rfl rfl).trans (ih (prior.trans (.single st)) rfl last)

theorem Accepted.layout (h : Accepted p)
    (prior : Walk p .all (initial p) w (.live k vs m))
    (part : Walk p .all (.live k vs m) v (.live l us n)) : Owned.Layout m n :=
  layouts h prior part rfl rfl

/-- A pointer saved at any earlier cut on this execution designates
the same ordinary scalar field in the new generation. The final value
comes from its current initialization. No successful load, prior lexical
certificate or matching route in the new memory is assumed. -/
theorem Accepted.saved (h : Accepted p)
    (prior : Walk p .all (initial p) w (.live k vs m))
    (oldPath : Owned.Route m key.addr.block fs j .int)
    (part : Walk p .all (.live k vs m) v (.live (.commitClass i key :: l) us n))
    (step : Step p .all (.live (.commitClass i key :: l) us n) t) :
    ∃ out x, t = .live l (.ptr key.addr :: us) out ∧
      (∀ id, out.lookup id = n.lookup id) ∧ out.lookup key.id = .ok (.loc key.addr) ∧
      Owned.Route out key.addr.block fs j .int ∧
      (fs.map Member.id).foldlM out.member (.loc key.addr) = .ok (.loc ⟨j,0⟩) ∧
      out.deref (.ptr ⟨j,0⟩) = .ok (.loc ⟨j,0⟩) ∧
      out.blocks[j]? = some (some x) ∧ x.phase = .live ∧
      x.generation = reservations (w ++ v) key.addr ∧
      ∀ z : Int, x.cells.getD 0 x.fill = .num z → out.load (.loc ⟨j,0⟩) = .ok (.num z) := by
  obtain ⟨out,old,rfl,pub,_,cnt,_,b,ls,rs,d,_,ms,_,post,_,pos⟩ :=
    h.publication (prior.trans part) step
  let r : Root := ⟨⟨key.addr,old.generation,d⟩,.live,ms⟩
  have mem : r ∈ b.roots := by rw [pos]; exact List.mem_append_right _ (.head _)
  have ro := post.current.2.2.2.1 r mem
  have pres := post.current.2.1.roots r mem
  have fm := post.current.1
  have layout := h.layout prior (part.trans (.single step))
  have route := layout.route fm oldPath pub.after
  obtain ⟨x,slot,plain,ty⟩ := route.leaf
  have proper : j ≠ r.ticket.addr.block := by
    intro eq
    obtain ⟨_,root,⟨_,record⟩,_⟩ := ro.root
    rw [eq,root] at slot
    cases slot
    rw [ty] at record
    cases record
  obtain ⟨_,here,live,gen,deref,read⟩ := ro.read fm pres rfl route.contained proper
  rw [slot] at here
  cases here
  have viaRoot := route.select ro fm pres rfl .self
  have ix : key.addr.index = 0 := ro.index
  have addr : (⟨key.addr.block,0⟩ : Addr) = key.addr := by rw [← ix]
  rw [addr] at viaRoot
  exact ⟨out,x,rfl,pub.aliases,(pub.aliases _).trans pub.named,route,viaRoot,deref,slot,
    live,gen.trans cnt,fun z => read z plain⟩

end Theseus.CoreLife

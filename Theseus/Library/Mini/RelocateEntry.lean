import Theseus.Library.Mini.RelocateAllocate
import Theseus.Library.Mini.ReserveErrors

/-! Enter the linked reserve_move body with a checked positive request.
The temporary's constructor sees the plan through this and the request
through the parameter binding in the enclosing function scope. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

def frame (m : Memory) (s : Site) (n : Nat) := Method.frame cls s.loc (.val "d29" n) m
def exit (k : Code) := Instr.endCall reserveMoveName .void :: k
def publishCode (k : Code) :=
  Instr.exec commit.declaration :: .exec (.eval commit.call) :: .leave :: exit k
def moveCode (k : Code) := Instr.exec index :: .exec loop :: publishCode k
def allocationCode (k : Code) := Instr.exec allocateLoop :: moveCode k

variable {p : Program} {m : Memory} {s : Site} {q : State} {b : Budget}
  {n j : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

theorem wrapper (h : Ready m s q) : Wrapper.Frame m (frame m s n) := by
  have a := Reserve.frame (id := "d29") (n := n) h
  exact ⟨a.size,a.prior,a.runtime⟩

theorem base (h : Ready m s q) (budget : PlanAt m q.plan b) (legal : b.Legal) :
    Base (frame m s n) s q b := by
  have f := wrapper (n := n) h
  have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  refine ⟨h.extend f.prior f.runtime,budget.transport (fun j _ => f.prior j) f.runtime,
    legal,m.blocks.size,rfl,by omega,h.outside,?_⟩
  simp [frame,Method.frame,Method.Arg.attach,Array.getElem?_push]

theorem args (h : Ready m s q) (n : Nat) :
    let g := temp (frame m s n) q n
    Eval p (Source.deref "130:20" planTy (Source.load "130:21" Source.plan))
      g.f.destination (.loc q.plan.loc) g.f.destination ∧
    Eval p (Source.readVar "130:27" "d29") g.f.destination (.num n) g.f.destination := by
  intro g
  have f := wrapper (n := n) h
  have prior (r : Nat) (lt : r < (frame m s n).blocks.size) :
      g.f.destination.blocks[r]? = (frame m s n).blocks[r]? := by
    simp only [Fresh.destination,g,temp,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)]
  have rt : g.f.destination.constantFloor = none := f.runtime
  have old : Ready g.f.destination s q := (h.extend f.prior f.runtime).extend prior rt
  have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  have self : Context g.f.destination s q := by
    refine ⟨m.blocks.size,rfl,by omega,h.outside,(prior _ (by rw [f.size];omega)).trans ?_⟩
    simp [frame,Method.frame,Method.Arg.attach,Array.getElem?_push]
  let d : Addr := ⟨m.blocks.size+1,0⟩
  have slot : Slot (frame m s n) d (Method.param .int (.num n)) 0 .int .live (.num n) :=
    ⟨by simp [d], by simp only [d,frame,Method.frame,Method.Arg.attach,
        Array.getElem?_push,Array.size_push,↓reduceIte],
     Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,f.runtime⟩
  exact ⟨Eval.dereference ((self.inside old.vector).loadPlan "130:21")
    old.layout.plan.direct.designate,eval_read (Eval.var rfl)
      (slot.transport (prior _ (by rw [f.size];simp [d])) rt) (by intro bad;cases bad)⟩

theorem enter (link : Header.Linked library p) (h : Ready m s q) (gt : q.cap < n) (le : n ≤ limit)
    (hd : gather order stack = ([.ptr s.loc,.num n],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+2 ≤ 2^31) :
    To p (.live (.invoke i reserveMoveName order :: k) stack m)
      (.live (.exec temporary :: allocationCode k) vs (frame m s n).enter) := by
  let arg := Method.Arg.val "d29" n
  let mem := localMem s arg m
  have yes : Eval p Source.moveTest mem (boolean ((n : Int) ≤ (q.cap : Int))) mem :=
    Eval.binary (x := n) (y := q.cap) (Method.val h.runtime)
      ((h.vector.inside (arg := arg) (by change "d29" ≠ "this"; decide)).loadCapacity _)
      rfl rfl rfl rfl
  rw [decide_eq_false (by omega : ¬(n : Int) ≤ q.cap)] at yes
  refine (Method.enter_checked (arg := arg) (cls := cls) (code := (Source.reserveMove rest).body)
    (result := .void) (barrier := false) rfl (definition link)
    (ordinary _ _) h.runtime room trivial h.layout.vector.direct.mostDerived
    (h.layout.vector.direct.checkCall (.inl rfl)) h.layout.vector.direct.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine (length_ok h (n := n) (by omega) "128:9" "128:13" "128:22" "128:28" "d29" _ _).trans ?_
  exact no_branch (yes := .block [.ret none]) yes _ _

theorem preallocate (link : Header.Linked library p) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (gt : q.cap < n) (le : n ≤ limit)
    (hd : gather order stack = ([.ptr s.loc,.num n],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+11+6*q.size ≤ 2^31) :
    Preallocated p (.live (.invoke i reserveMoveName order :: k) stack m)
      (frame m s n) s q n b (moveCode k) vs := by
  let g := temp (frame m s n) q n
  have f := wrapper (n := n) h
  have a := base (n := n) h budget legal
  have hp : PlanAt g.f.before g.r b := a.plan.enter
  have evals := args (p := p) h n
  have init := Growth.success (g := g) (k := allocationCode k) (vs := vs)
    (i := Source.info "130:16" ty) link hp
    (by change (frame m s n).blocks.size+9 ≤ _;rw [f.size];omega)
    rfl evals.1 evals.2 (fun _ _ => ordinary _ _) legal ok le
  have space : q.size ≤ n := Nat.le_trans h.layout.legal.space (Nat.le_of_lt gt)
  have front := seed a ok (by omega : 0 < n) le space
  have run := allocate (vs := vs) (k := moveCode k) link front
    (fun _ _ => ordinary _ _) safe (by rw [f.size];omega)
  refine run.lead ((enter link h gt le hd ordinary (by omega)).trans (init.trans ?_))
  exact Segment.one rfl rfl

end Theseus.Library.Mini.Relocate

import Theseus.Logic.PreInc
import Theseus.Logic.Scalar
import Theseus.Logic.Specs

/-! Statement rules for the scalar reference fragment. The symbolic
variable ranges over all caller locations and generations. The only
canonicalization concerns the singleton sparse map of a scalar object. -/
namespace Theseus.Logic.Source

structure Slot (id : String) where
  mem : Memory
  addr : Addr
  block : Block
  old : Int
  get : mem.lookup id = .ok (.loc addr)
  live : HasInt mem addr block old
  shape : block.cells = (∅ : Std.TreeMap Nat Value).insert 0 (.num old)

variable {id : String} {n z y r : Int} {p : Program} {s yes no : Stmt}
  {ss : List Stmt} {i j : Info} {e : Expr} {P : Prop}

namespace Slot
variable (u : Slot id)

def atValue (n : Int) := putInt u.mem u.addr u.block n

def cell (n : Int) := {u.block with cells := u.block.cells.insert 0 (.num n)}

theorem current : u.atValue u.old = u.mem := by
  have back : u.cell u.old = u.block := by
    have same : u.block.cells.insert 0 (.num u.old) = u.block.cells := by
      rw [u.shape]; rfl
    unfold cell
    rw [same]
  have eq : u.mem.blocks.setIfInBounds u.addr.block (some u.block) = u.mem.blocks := by
    apply Array.ext_getElem?
    intro j
    rw [Array.getElem?_setIfInBounds]
    split
    · subst j
      rw [ite_eq_left u.live.bound, u.live.present]
    · rfl
  change Memory.mk (u.mem.blocks.setIfInBounds u.addr.block (some (u.cell u.old))) _ = _
  rw [back,eq]

theorem access (n : Int) : HasInt (u.atValue n) u.addr (u.cell n) n := u.live.put n

theorem valid (n : Int) : ∀ x v, single id n x v → Access (u.atValue n) x v := by
  rintro x v ⟨hx,hv⟩
  subst x v
  exact ⟨_,u.get,(u.access n).load⟩

theorem overwrite (n z : Int) :
    putInt (u.atValue n) u.addr (u.cell n) z = u.atValue z := by
  simp only [atValue, cell, putInt, Array.setIfInBounds_setIfInBounds, u.shape]
  rfl

def enter : Slot id :=
  ⟨u.mem.enter,u.addr,u.block,u.old,u.get,
    ⟨u.live.nz,u.live.idx,u.live.present,u.live.ty,u.live.size,u.live.live,
     u.live.scalar,u.live.cells,u.live.runtime⟩,u.shape⟩
end Slot

def Updates (p : Program) (id : String) (n : Int) (s : Stmt) (z : Int) : Prop :=
  ∀ u : Slot id, Exec p s (u.atValue n) (u.atValue z)

/-- A list ending in a return leaves the pending return jump in the
caller-supplied lexical context. The function rule runs the two exits. -/
def Body (p : Program) (id : String) (n : Int) (ss : List Stmt) (z r : Int) : Prop :=
  ∀ (u : Slot id) k vs,
    To p (.live (ss.map Instr.exec ++ k) vs (u.atValue n))
      (.live (.jump .ret :: k) (.num r :: vs) (u.atValue z))

theorem Updates.assign (rhs : Reads p (single id n) e z) :
    Updates p id n (.eval (.binary i "=" (.var j id) e)) z := by
  intro u
  rw [← u.overwrite n z]
  exact Exec.discard (Eval.assign (rhs _ (u.valid n)) (Eval.var u.get) (u.access n))

/-- Both the prefix and postfix statement forms discard the operator's
result. Their stores have the same checked arithmetic obligation. -/
theorem Updates.inc {post : Bool} (ty : i.ty = .int) (bound : Fits (n+1)) :
    Updates p id n (.eval (.unary i "++" post (.var j id))) (n+1) := by
  intro u
  rw [← u.overwrite n (n+1)]
  have h := u.access n
  cases post
  · exact Exec.discard (Eval.preinc (Eval.var u.get) ty h.modifiable h.load bound (h.write _))
  · exact Exec.discard (Eval.postinc (Eval.var u.get) ty h.modifiable h.load bound (h.write _))

theorem Updates.dec {post : Bool} (ty : i.ty = .int) (bound : Fits (n-1)) :
    Updates p id n (.eval (.unary i "--" post (.var j id))) (n-1) := by
  intro u
  rw [← u.overwrite n (n-1)]
  have h := u.access n
  exact Exec.discard (Eval.dec (Eval.var u.get) ty h.modifiable h.load bound (h.write _))

theorem Updates.block (step : Updates p id n s z) : Updates p id n (.block [s]) z := by
  intro u k vs
  refine To.compose Arguments.block ?_
  exact (step u.enter _ _).trans (To.leave rfl)

theorem Updates.skip : Updates p id n .skip n := fun _ => Exec.skip

theorem Body.next (write : Updates p id n s y) (rest : Body p id y ss z r) :
    Body p id n (s :: ss) z r :=
  fun u k vs => To.compose (write u _ _) (rest u k vs)

theorem Body.ret (read : Reads p (single id n) e y) (store : n = z) (result : y = r) :
    Body p id n [.ret (some e)] z r := by
  subst z r
  exact fun u _ _ => Arguments.ret (read _ (u.valid n))

/-- The conversion on a returned prefix increment loads the new value. -/
theorem Body.retInc {cast : Info} (ty : i.ty = .int) (bound : Fits (n+1)) :
    Body p id n [.ret (some (.cast cast "LValueToRValue"
      (.unary i "++" false (.var j id))))] (n+1) (n+1) := by
  intro u k vs
  rw [← u.overwrite n (n+1)]
  have h := u.access n
  exact Arguments.ret (Eval.load (Eval.preinc (Eval.var u.get) ty h.modifiable h.load
    bound (h.write _)) (h.put _))

/-- A postfix increment yields the old prvalue and updates the referent.
Expose both equalities so the contract can use a different arithmetic form. -/
theorem Body.retPostInc (ty : i.ty = .int) (bound : Fits (n+1))
    (store : n+1 = z) (result : n = r) :
    Body p id n [.ret (some (.unary i "++" true (.var j id)))] z r := by
  subst z r
  intro u k vs
  rw [← u.overwrite n (n+1)]
  have h := u.access n
  exact Arguments.ret (Eval.postinc (Eval.var u.get) ty h.modifiable h.load bound (h.write _))

theorem Body.branch (test : Test p (single id n) e P)
    (hit : P → Body p id n (yes :: ss) z r) (miss : ¬P → Body p id n (no :: ss) z r) :
    Body p id n (.branch e yes no :: ss) z r := by
  classical
  intro u k vs
  let tailK := ss.map Instr.exec ++ k
  let choice := Instr.choose e.info [.exec yes] [.exec no]
  refine To.step (u := .live (.eval e :: choice :: tailK) vs (u.atValue n)) rfl rfl ?_
  refine To.compose (test _ (u.valid n) (inferInstance : Decidable P) _ _) ?_
  by_cases h : P
  · rw [decide_eq_true h]
    exact To.compose (To.choose (b := true) rfl) (hit h u k vs)
  · rw [decide_eq_false h]
    exact To.compose (To.choose (b := false) rfl) (miss h u k vs)

end Theseus.Logic.Source

import Theseus.Framework.Placement
import Theseus.Framework.NestedCall

/-! Publish a live object only after a normal return and destructor
registration. The proof keeps both the dynamic scope and the allocated
root. All private frame and initializer slots become holes. -/
namespace Theseus.Framework.Destination
open Library.OneField Library.Method Logic Logic.Indexed

variable {d : Destination} {m out : Memory} {p : Program} {arg : Arg} {fn : String}
  {e : Expr} {n : Nat} {vs stack : Stack} {k : Code} {order : List Nat} {i : Info} {v : Value}

theorem publishedSize (d : Destination) (m : Memory) (v : Value) (n : Nat) :
    (d.published m v n).blocks.size = m.blocks.size + (1+n) := by
  simp [published,Object.holes_size,Nat.add_assoc]

theorem other (d : Destination) {j : Nat} (lt : j < m.blocks.size) (ne : j ≠ d.root) :
    (d.published m v n).blocks[j]? = m.blocks[j]? := by
  unfold published
  rw [Object.holes_at (by simp; omega)]
  simp [Array.getElem?_push,ne.symm,Nat.ne_of_lt lt]

theorem publishedField (d : Destination) (m : Memory) (v : Value) (n : Nat) :
    (d.published m v n).blocks[m.blocks.size]? =
      some (some (member d.root 0 (.ptr d.pointee) v)) := by
  unfold published
  rw [Object.holes_at (by simp)]
  simp only [Array.getElem?_push,Array.size_setIfInBounds,↓reduceIte]

namespace Reserved

theorem publishedHeader (h : d.Reserved m) (v : Value) (n : Nat) :
    (d.published m v n).blocks[d.root]? = some (some ((d.site m).header .live)) := by
  unfold published
  rw [Object.holes_at (by simp; exact Nat.lt_succ_of_lt h.bound)]
  simp [Array.getElem?_push,h.bound,Nat.ne_of_lt h.bound]

theorem publishedRuntime (h : d.Reserved m) (v : Value) (n : Nat) :
    (d.published m v n).constantFloor = none := by
  simpa [Memory.constantFloor,h.scopes,published,registered,Memory.schedule] using h.runtime

theorem register (h : d.Reserved m) (v : Value) (n : Nat) :
    (padded (d.initialized m v) n).onExit d.destructor (.loc d.loc) = d.published m v n := by
  have lt : d.root < (d.initialized m v).blocks.size := by
    simp [initialized,provisional]; exact Nat.lt_succ_of_lt h.bound
  have present : (padded (d.initialized m v) n).blocks[d.loc.block]? =
      some (some ((d.site m).header .constructing)) := (Object.holes_at lt n).trans (h.header _)
  have scopes : (padded (d.initialized m v) n).scopes = d.named :: d.outer := h.scopes
  simp only [Memory.onExit,Memory.markLive,present,scopes]
  have update := congrArg Memory.blocks ((Extension.holes n).commute _ _
    (some ((d.site m).header .live)) lt)
  change Memory.mk (overwrite ((Extension.holes n).apply (d.initialized m v)) d.root
    (some ((d.site m).header .live))).blocks (d.registered :: d.outer) = _
  rw [update]
  simp [published,Extension.holes,overwrite,padded,initialized,provisional,Array.setIfInBounds,
    Array.set_push,h.bound,Nat.lt_succ_of_lt h.bound]

theorem complete (h : d.Reserved m) (notMain : fn ≠ "main") (cost : n = 0 ∨ arg.cost = 1) :
    To p (.live (d.finish i fn k) vs ((d.context arg n).apply (d.initialized m v)))
      (.live k vs (d.published m v (n+arg.cost))) := by
  let post := padded (d.initialized m v) (n+arg.cost)
  let pre := (d.context arg n).apply (d.initialized m v)
  let rest := Instr.barrier :: .drop :: d.resume i k
  have leave : To p (.live (.leave :: rest) (.unit :: vs) pre) (.live rest (.unit :: vs) post) := by
    rcases cost with rfl | one
    · unfold post
      rw [Nat.zero_add]
      exact Library.Method.leave (a := d.loc) (arg := arg) (cls := d.cls)
    · unfold post
      rw [one]
      exact leave_padded one _
  refine Arguments.block.trans ((To.leave rfl).trans ?_)
  refine To.step (u := .live (.leave :: rest) (.unit :: vs) pre) ?_ rfl ?_
  · change [fallthrough fn .void rest vs pre] = _
    simp [fallthrough,notMain]
    rfl
  refine leave.trans ?_
  refine To.step (u := .live (.drop :: d.resume i k) (.unit :: vs) post) rfl rfl ?_
  refine To.step (u := .live (d.resume i k) vs post) rfl rfl ?_
  refine (To.register d.destructor (.loc d.loc)).trans ?_
  unfold post
  rw [h.register]
  refine Segment.one ?_ rfl
  have phase : (d.published m v (n+arg.cost)).phaseAt d.root = some .live := by
    simp [Memory.phaseAt,h.nz,h.publishedHeader]
    rfl
  have same : (Value.loc d.loc == Value.loc d.loc) = true := by
    change ((d.root == d.root) && true) = true
    simp
  change [finishLocal i d.binding d.loc k (.loc d.loc :: vs) _] = _
  simp only [finishLocal,pop,Theseus.checked,phase,same,binding,Bind.bind,Except.bind,
    show d.loc.block = d.root from rfl]
  rfl

end Reserved

def Initializer (d : Destination) (p : Program) (i : Info) (fn : String) (arg : Arg)
    (k : Code) (vs : Stack) (e : Expr) (m out : Memory) (x : Addr) (n : Nat) : Prop :=
  let next := .initField e.info none d.memberName :: d.finish i fn k
  To p (.live (.eval e :: next) vs ((d.context arg 0).apply (d.start m)))
    (.live next (.ptr x :: vs) ((d.context arg n).apply (d.start out)))

/-- Open constructor effect for a call with zero or one explicit argument.
The destination already exists, and evaluating the argument can have
advanced the allocation frontier. The resume code is arbitrary. -/
def Publish (d : Destination) (p : Program) (fn : String) (i : Info) (args : Stack)
    (m out : Memory) (v : Value) (cost : Nat) (k : Code) (vs : Stack) :=
  To p (.live (.construct i fn (List.range args.length) :: .initLocal i d.binding d.loc :: k)
      (args ++ vs) m)
    (.live k vs (d.published out v cost))

theorem build (arg : Arg) (out : Memory) (x : Addr) (n : Nat) (h : d.Reserved m)
    (ctor : d.Constructor p fn arg e)
    (ty : i.ty = .record d.cls) (args : gather order stack = (arg.values,vs))
    (valid : arg.valid (d.start m)) (room : m.blocks.size + 1 + arg.cost ≤ 2^31)
    (cost : n = 0 ∨ arg.cost = 1) (after : d.Reserved out)
    (initial : d.Initializer p i fn arg k vs e m out x n) :
    To p (.live (.construct i fn order :: .initLocal i d.binding d.loc :: k) stack m)
      (.live k vs (d.published out (.ptr x) (n+arg.cost))) :=
  (ctor.startup h ty args valid room).trans (Segment.trans initial
    ((after.store ctor.distinct x).trans (after.complete ctor.notMain cost)))

end Theseus.Framework.Destination

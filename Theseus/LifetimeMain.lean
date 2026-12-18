import Theseus.LifetimeSyntax

/-! The outer declaration and exception boundary. Reservation starts in
`initial`; normal scope exit consumes the one lexical registration; an
exceptional exit discharges the catch-all after the failed root is released. -/

namespace Theseus.Lifetime
open Memory

def rootBlock (n : String) : Block :=
  { storage := .auto, phase := .reserved, localDecl := some "root", ty := some (.record n)
    size := 1, fill := .uninit, cells := Std.TreeMap.ofList ([] : List (Nat × Value)) }

def sharedScope (g : Addr) : Scope := { names := [("g", g)], owned := [g.block] }

def rootScope (n : String) (a : Addr) : Scope :=
  { names := [((rootVar n).id, a)], owned := [a.block] }

def registeredScope (n : String) (a : Addr) (d : String) : Scope :=
  {rootScope n a with exits := [(d,.loc a)]}

def rootK (n : String) (a : Addr) : Code :=
  [.initLocal (info n) (rootVar n) a, .leave, .handler [(none,.skip)] [], .endCall "main" .int]

def normalK : Code := [.expire, .handler [(none,.skip)] [], .endCall "main" .int]

variable {p : Program} {m : Memory} {n d : String} {a g : Addr} {ex : ExceptionObject}

namespace MainProof

private def reserved : Block :=
  { storage := .auto, phase := .reserved, localDecl := some "g", ty := some .int
    size := 1, fill := .uninit, cells := Std.TreeMap.ofList ([] : List (Nat × Value)) }

private def scalar : Block :=
  {reserved with phase := .live, cells := reserved.cells.insert 0 (.num 0)}

private def initialScalar (b : Block) : Memory :=
  {blocks := #[none, some b], scopes := [sharedScope ⟨1,0⟩]}

private def start (n : String) : Memory :=
  {blocks := #[none, some scalar, some (rootBlock n)]
   scopes := [rootScope n ⟨2,0⟩, sharedScope ⟨1,0⟩]}

private theorem empty (m : Memory) : Pending m [] := by
  constructor <;> simp [ids]

private theorem blank : NoRecords {} := by
  intro i b slot
  have lt : i < 1 := (Array.getElem?_eq_some_iff.mp slot).choose
  obtain rfl : i = 0 := by omega
  cases slot

private theorem scalar_only {b : Block} (ty : b.ty = some .int) :
    NoRecords (initialScalar b) := by
  intro i c slot
  have lt : i < 2 := (Array.getElem?_eq_some_iff.mp slot).choose
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · cases slot
  · change some (some b) = some (some c) at slot
    cases slot
    simp [IsRecord, ty]

private theorem start_graph (n : String) : Heap (start n) := by
  refine Heap.start (i := 2) (b := rootBlock n) ?_ (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
  intro i c found ty
  have lt : i < 3 := (Array.getElem?_eq_some_iff.mp found).choose
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
  · cases found
  · change some (some scalar) = some (some c) at found
    cases found
    simp [IsRecord, scalar, reserved] at ty
  · change some (some (rootBlock n)) = some (some c) at found
    cases found
    exact ⟨rfl,rfl⟩

private theorem idle {k : Code} {vs : Stack} {t : State} {phase : Bool}
    (none : NoRecords m) (st : Step p .fixed (.live k vs m) t)
    (tail : Safe p phase [] t)
    (unique : Single (.live k vs m) := by rfl)
    (silent : Quiet (.live k vs m) t := by rfl) :
    Safe p phase [] (.live k vs m) :=
  .silent ((empty m).protect (.empty none)) st unique silent tail

private theorem finish_main (sc : m.scopes = [sharedScope g]) (none : NoRecords m) :
    Safe p true [] (.live [.endCall "main" .int] [] m) := by
  refine idle none .fall ?_
  change Safe p true [] (.live [.leave] [.num 0] m)
  refine idle none .leave ?_
  rw [cleanup_empty sc rfl]
  exact idle none .expire (idle none.leave .finish .done (silent := none.leave))

end MainProof

open MainProof

/-- Releasing a record cannot introduce a destructor for an independent
scalar exception. No assumption on either address or on the owner graph. -/
theorem exceptionDtor_after_end (h : exceptionDtor m ex = none) (a : Addr) :
    exceptionDtor (m.endRecord (.loc a)) ex = none := by
  cases loc : ex.loc <;> try simp [exceptionDtor, loc]
  rename_i v
  rcases now : (m.endRecord (.loc a)).blocks[v.block]? with _ | (_ | b) <;>
    simp
  have old := before_endRecord (m := m) a now
  simpa [exceptionDtor, loc, old] using h

theorem main_start (found : p.funcs.find? (·.name == "main") = some (entry n))
    (hlp : p.funcs.find? (·.name == helper.name) = some helper) (link : p.moduleLink = none)
    (resume : ∀ (m : Memory) (a g : Addr), m.blocks.size = 3 →
      World p g m [] → g.block < a.block → a.index = 0 →
      m.blocks[a.block]? = some (some (rootBlock n)) →
      m.scopes = [rootScope n a, sharedScope g] →
      Safe p false [] (.live (.eval (make n) :: rootK n a) [] m)) :
    Safe p false [] (initial p) := by
  simp only [initial, found, link, Option.toList_none, List.map_nil, List.nil_append, entry]
  have first : NoRecords (initialScalar reserved) := scalar_only rfl
  have rest : NoRecords (initialScalar scalar) := scalar_only rfl
  refine idle blank .seq ?_
  refine idle blank (.decl (.direct (m' := initialScalar reserved) (a := ⟨1,0⟩)
    rfl rfl (by intro _ _ eq; cases eq) rfl)) ?_
  refine idle first .lit ?_
  refine idle first (.initLocal (.scalar (m' := initialScalar scalar) (by simp) rfl)) ?_
  refine idle rest .attempt ?_
  refine idle rest .block ?_
  refine idle rest (.decl (.direct (m' := start n) (a := ⟨2,0⟩)
    rfl rfl (by intro _ _ eq; cases eq) rfl)) ?_
  refine resume (start n) ⟨2,0⟩ ⟨1,0⟩ rfl ?_ (by decide) rfl rfl rfl
  exact ⟨⟨by decide, rfl, scalar, rfl, rfl, rfl, rfl⟩, rfl, rfl, hlp,
    empty _, by simp [ids], start_graph n⟩

/-- Scope exit after publication executes the registered destructor.
The declaration's result is checked against the actual live block. -/
theorem main_registered {x : Debt} (q : Queue) (g : Addr) (n : String)
    (pending : Pending m (x :: q)) (heap : Heap m)
    (sc : m.scopes = [registeredScope n x.addr x.dtor, sharedScope g]) :
    Path p (fun s => Protect (x :: q) s ∧ Plain s)
      (.live (rootK n x.addr) [.loc x.addr] m) [] (.live (x.ticket.instr :: normalK) [] m) := by
  obtain ⟨valid, ix, _, live, _⟩ := pending.valid x (.head _)
  have present := pending.get x (.head _)
  have same (a : Addr) : (Value.loc a == Value.loc a) = true := by
    change (a.block == a.block && a.index == a.index) = true
    simp
  have ok : (Value.loc x.addr == Value.loc x.addr && m.phaseAt x.addr.block == some .live) = true := by
    simp [same, phaseAt, valid, present, live]
    rfl
  have eta : Addr.mk x.addr.block 0 = x.addr := by rw [← ix]
  have cleanup : cleanupCode m = [x.ticket.instr, .expire] := by
    simp [cleanupCode, actions, sc, registeredScope, rootScope, interleaveExits, present,
      live, show (Phase.live != Phase.ended) = true by rfl, same, eta]
    rfl
  unfold rootK
  refine Path.cons (w := []) ⟨pending.protect heap, fun _ h => h⟩
    (.initLocal (.constructed rfl ok)) rfl ?_
  refine Path.cons (w := []) ⟨pending.protect heap, fun _ h => h⟩ .leave rfl ?_
  rw [cleanup]
  exact .refl

theorem main_normal (sc : m.scopes = [registeredScope n a d, sharedScope g])
    (none : NoRecords m) :
    Safe p true [] (.live normalK [] m) := by
  have pop : m.leave.scopes = [sharedScope g] := by
    simp only [leave, sc, registeredScope, rootScope, List.foldl_cons, List.foldl_nil]
    split <;> rfl
  exact idle none .expire (idle none.leave .handler (finish_main pop none.leave))

theorem main_failed (sc : m.scopes = [rootScope n a, sharedScope g])
    (dead : m.blocks[a.block]? = some none) (h : exceptionDtor m ex = none)
    (clear : NoRecords m) :
    Safe p true [] (.live (.propagate ex :: rootK n a) [] m) := by
  have retire_dead : retire m.blocks.size m.blocks a.block = m.blocks := by
    cases m.blocks.size with
    | zero => rfl
    | succ len => rw [retire, dead]
  have pop : m.leave = {m with scopes := [sharedScope g]} := by
    simp only [leave, sc, rootScope, List.foldl_cons, List.foldl_nil, dead, expire, retire_dead]
  refine idle clear (.unwindCleanup (code := [.leave])
    (rest := [.handler [(none,.skip)] [], .endCall "main" .int]) rfl) ?_
  refine idle clear .leave ?_
  rw [cleanup_empty sc rfl]
  refine idle clear .expire ?_
  rw [pop]
  refine idle clear (.catchException (x := none) (body := .skip)
    (rest := [.endCall "main" .int]) (saved := []) rfl) ?_
  refine idle clear .skip ?_
  refine idle clear .leave ?_
  refine idle clear .expire ?_
  have unheld : ¬Held ex [.endCall "main" .int] := by
    simp [← held_iff, held]
  refine idle clear (.endCatch (.scalar unheld h)) ?_
  refine finish_main (g := g) ?_ (NoRecords.endException (obj := ex.loc) ?_)
  · simp [endException]
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  · exact clear

end Theseus.Lifetime

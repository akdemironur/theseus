import Theseus.Framework.Direct
import Theseus.Framework.ScalarWitness
import Theseus.Logic.SegmentSound

/-! Connect a finite execution of a void body to the caller's ordinary memory
predicates. Only the proof mentions the symbolic store and its frame. -/
namespace Theseus.Framework.Buffer.Direct
open Logic Logic.Indexed Scalar.Witness

def intArray (m : Memory) (a : Addr) (xs : List Int) : Prop :=
  a.block ≠ 0 ∧ ∃ b : Block, m.blocks[a.block]? = some (some b) ∧
    b.ty = some .int ∧ b.elements = none ∧ a.index + xs.length ≤ b.size ∧
    ∀ j x, xs[j]? = some x → Memory.cellPhase b (a.index + j) = .live ∧
      b.cells.getD (a.index + j) b.fill = .num x

theorem witness (xs : List Int) : intArray (caller xs) base xs := by
  refine ⟨by decide, block xs, rfl, rfl, rfl, ?_, ?_⟩
  · exact Nat.zero_add _ ▸ Nat.le_max_right 1 _
  · intro j x get
    obtain ⟨b, _, present, _, _, phase, stored, _⟩ := live xs j x get
    cases Option.some.inj (Option.some.inj (show some (some (block xs)) = some (some b) from present))
    exact ⟨phase, stored⟩

variable {p : Program} {m store out : Memory} {a : Addr} {xs ys : List Int}
  {cost : Nat} {post : List Int → Prop} {i : Info} {order : List Nat} {k : Code}
  {stack vs : Stack} {c : Input}

theorem recover (frame : Frame c.caller store out c.base cost []) (values : Contents c store ys) :
    intArray out c.base ys ∧ Outside c.caller out c.base c.length := by
  have same := frame.same _ frame.within
  constructor
  · obtain ⟨b, present, ty, scalar, size⟩ := (frame.range c.valid).allocated
    refine ⟨c.valid.nz, b, present, ty, scalar, values.length.symm ▸ size, ?_⟩
    intro j x h
    obtain ⟨d, slot⟩ := values.values _ _ h
    cases Option.some.inj (Option.some.inj (slot.present.symm.trans (same.trans present)))
    exact ⟨slot.state, slot.stored⟩
  · intro b present
    obtain ⟨cells, entry, outside⟩ := values.outside b present
    exact ⟨cells, same.symm.trans entry, outside⟩

/-- The caller fixes the argument values and the continuation. Actual C++
parameter names, lexical scopes and the cost of the body have to match. -/
theorem call (d : Definition p) (args : List Scalar.Arg)
    (params : d.fn.params = args.map Scalar.Arg.param) (void : d.fn.result = .void)
    (direct : isVirtual d.key = false) (ordinary : d.key ≠ "main")
    (plain : args.head?.map (fun x => x.param.id) ≠ some "this")
    (arity : args.length ≤ cost) (runtime : m.constantFloor = none)
    (view : intArray m a xs) (room : m.blocks.size + cost ≤ 2^31)
    (gathered : gather order stack = (args.map Scalar.Arg.value, vs))
    (body : ∀ c : Input, c.caller = m → c.base = a →
      Runs p c (Scalar.env args) args.length xs [d.fn.body] (Returns cost post)) :
    ∃ out ys, post ys ∧ intArray out a ys ∧
      (out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size + cost ∧
        (∀ j, j < m.blocks.size → j ≠ a.block → out.blocks[j]? = m.blocks[j]?) ∧
        (∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none) ∧
        Outside m out a xs.length) ∧
      Behavior.MustReach p (.live (.invoke i d.key order :: k) stack m)
        (.live k (.unit :: vs) out) (fun x y => RollbackTrace.observe x y = []) := by
  obtain ⟨nz, b, present, ty, scalar, size, cells⟩ := view
  have range : Range m a xs.length := ⟨nz, ⟨b, present, ty, scalar, size⟩, runtime⟩
  let c : Input := ⟨0, m, a, b.generation, xs.length, range⟩
  have values : Values c m xs := by
    intro j x h
    obtain ⟨phase, stored⟩ := cells _ _ h
    have hj := (List.getElem?_eq_some_iff.mp h).choose
    exact ⟨b, nz, present, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) size, ty, rfl,
      phase, stored, trivial, runtime⟩
  have initial : Contents c m xs :=
    { values, length := rfl, outside := fun b h => ⟨b.cells, h, fun _ _ => rfl⟩ }
  obtain ⟨cur, f, enter⟩ := Scalar.invoke (info := i) (k := k) d args params void direct plain
    (Frame.start range) (by omega) gathered
  obtain ⟨_, _, _, _, zs, ⟨_, rfl, rfl, done⟩, g, result, steps⟩ :=
    body c rfl rfl m cur (.endCall d.key .void :: barrier d.fn.nonThrowing k) vs f initial
  obtain ⟨data, outside⟩ := recover g.leave result
  have h := g.leave.visible
  exact ⟨_, zs, done, data, ⟨h.scopes, h.size, h.other, h.retired, outside⟩,
    To.sound (enter.trans (steps.trans (Buffer.leave g ordinary _)))⟩

end Theseus.Framework.Buffer.Direct

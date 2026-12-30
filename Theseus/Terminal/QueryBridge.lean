/-! Keep the public query theorem on the execution model. The generated
proof builds the automation's read-only view from the stated memory
conditions, then projects its segment to all modeled executions. -/
namespace Theseus.Terminal.QueryBridge

/-- `values` lists the modeled arguments in declaration order. -/
def spec (slots : Nat) (values : String) : String := s!"
def privateSlots : Nat := {slots}

-- An empty slice needs no live cells and may start at null.
def liveInput (m : Memory) (a : Addr) (xs : List Int) : Prop :=
  ∀ (j : Nat) (x : Int), xs[j]? = some x →
    ∃ b : Block, a.block ≠ 0 ∧ m.blocks[a.block]? = some (some b) ∧
      a.index + j < b.size ∧ b.ty = some .int ∧
      Memory.cellPhase b (a.index + j) = .live ∧
      b.cells.getD (a.index + j) b.fill = .num x ∧ b.elements = none

def preservesCaller (m out : Memory) : Prop :=
  out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size + privateSlots ∧
  (∀ j, j < m.blocks.size → m.blocks[j]? = out.blocks[j]?) ∧
  (∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none)

def Claim (p : Program) : Prop :=
  ∀ (m : Memory) (a : Addr) (xs : List Int) (key : Int),
    m.constantFloor = none → a.block < m.blocks.size → liveInput m a xs →
    allowed xs key → m.blocks.size + privateSlots ≤ 2^31 →
    ∀ (i : Info) (k : Code) (vs : Stack) (order : List Nat) (stack : Stack),
      gather order stack = ([{values}], vs) →
      let answer : Int := objective xs key
      (-2147483648 : Int) ≤ answer ∧ answer ≤ 2147483647 ∧
      ∃ out : Memory, preservesCaller m out ∧
        Behavior.MustReach p (.live (.invoke i symbol order :: k) stack m)
          (.live k (.num answer :: vs) out) (fun x y => RollbackTrace.observe x y = [])
"

def proof : String := "
theorem result : Claim program := by
  intro m a xs key runtime within live valid room i k vs order stack gathered
  let view : View := ⟨m, a, xs, runtime, within, by
    intro j x h
    obtain ⟨b, nz, present, bound, ty, phase, stored, scalar⟩ := live j x h
    exact ⟨b, b.generation,
      ⟨nz, present, bound, ty, rfl, phase, stored, trivial, runtime⟩, scalar⟩⟩
  obtain ⟨fits, out, frame, run⟩ := correct view key valid room i k vs order stack gathered
  exact ⟨fits.1, fits.2, out,
    ⟨frame.visible.scopes, frame.size, frame.same, frame.visible.retired⟩, run.sound⟩
"

end Theseus.Terminal.QueryBridge

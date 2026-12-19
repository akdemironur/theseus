import Theseus.Memory
import Theseus.Library.Ring.Library

/-! Layout witnesses for the concrete pointer-pair specialization. -/

namespace Theseus.Library.Ring

def ringName :=
  "nonstd::ring_span_lite::ring_span<int, nonstd::ring_span_lite::default_popper<int>, false>"

def iteratorName :=
  "nonstd::ring_span_lite::detail::ring_iterator<nonstd::ring_span_lite::ring_span<int>, false>"

def popperName := "nonstd::ring_span_lite::default_popper<int>"

def shape (records : List Record) (name : String) :
    Option (Nat × Nat × List (Nat × Nat)) := do
  let r ← records.find? (·.name == name)
  let l ← (Memory.layout records (records.length + 1) r.fields).toOption
  return (l.size, l.alignment, l.slots)

set_option maxRecDepth 4096

theorem ring_layout :
    shape library.records ringName = some (32, 8, [(0, 8), (8, 8), (16, 8), (24, 8), (0, 0)]) := by
  decide +kernel

theorem iterator_layout :
    shape library.records iteratorName = some (16, 8, [(0, 8), (8, 8)]) := by
  decide +kernel

theorem popper_layout : shape library.records popperName = some (1, 1, []) := by
  decide +kernel

def reserved (records : List Record) : Option (Nat × Nat × Option (Nat × Nat)) := do
  let r ← records.find? (·.name == ringName)
  let (m, x) ← (({} : Memory).record r.fields (some (.record r.name)) records).toOption
  let .loc a ← (m.member x ("field:" ++ ringName ++ "/m_data")).toOption | none
  let .loc b ← (m.member x ("overlap:" ++ ringName ++ "/m_popper")).toOption | none
  return (a.block, b.block, m.relative a b)

/-- In the initially empty memory the pointer and popper have different
    storage identities at offset zero. -/
theorem popper_identity : reserved library.records = some (2, 6, some (0, 0)) := by
  decide +kernel

end Theseus.Library.Ring

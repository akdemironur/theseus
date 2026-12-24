import Theseus.Memory

/-! Public names, footprint and logical sequence update for the selected
ring-span-lite specialization. No library program or bodies are imported. -/
namespace Theseus.Library.Ring

def shape (records : List Record) (name : String) :
    Option (Nat × Nat × List (Nat × Nat)) := do
  let r ← records.find? (·.name == name)
  let l ← (Memory.layout records (records.length + 1) r.fields).toOption
  return (l.size, l.alignment, l.slots)

def ringName :=
  "nonstd::ring_span_lite::ring_span<int, nonstd::ring_span_lite::default_popper<int>, false>"

def iteratorName :=
  "nonstd::ring_span_lite::detail::ring_iterator<nonstd::ring_span_lite::ring_span<int>, false>"

def popperName := "nonstd::ring_span_lite::default_popper<int>"

def ctorName := "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EEC1IPiEET_S7_S3_"

def sizeName := "_ZNK6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE4sizeEv"
def capacityName := "_ZNK6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE8capacityEv"
def emptyName := "_ZNK6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE5emptyEv"
def fullName := "_ZNK6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE4fullEv"

def popFrontName :=
  "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE9pop_frontEv"

inductive Overload where
  | lvalue
  | rvalue

namespace Overload

def name : Overload → String
  | .lvalue =>
      "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE9push_backILb1ETnNSt9enable_ifIXT_EiE4typeELi0EEEvRKi"
  | .rvalue =>
      "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE9push_backILb1ETnNSt9enable_ifIXT_EiE4typeELi0EEEvOi"

end Overload

structure Counts where
  loc : Addr
  used : Addr
  limit : Addr
  usedGen : Nat
  limitGen : Nat

structure Indices extends Counts where
  front : Addr
  frontGen : Nat
  separate : front.block ≠ used.block

structure Site extends Indices where
  data : Addr
  dataGen : Nat
  popper : Addr
  base : Addr
  gen : Nat
  frontLimit : front.block ≠ limit.block
  usedLimit : used.block ≠ limit.block

def Site.outside (s : Site) (d : Addr) : Prop :=
  d.block ≠ s.base.block ∧ d.block ≠ s.loc.block ∧ d.block ≠ s.data.block ∧
  d.block ≠ s.front.block ∧ d.block ≠ s.used.block ∧ d.block ≠ s.limit.block ∧
  d.block ≠ s.popper.block

def Model.window (n : Nat) (xs : List α) (x : α) : List α :=
  (xs ++ [x]).drop (xs.length + 1 - n)

end Theseus.Library.Ring

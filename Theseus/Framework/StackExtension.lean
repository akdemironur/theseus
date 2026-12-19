import Theseus.Framework.FieldEffect

/-! Transport an open field contract through additional stack frames.
The extension may add local scopes and fresh blocks, but must commute
with writes and releases at every previously allocated key. -/
namespace Theseus.Framework
open Logic Logic.Indexed Library.Method

def overwrite (m : Memory) (j : Nat) (b : Option Block) : Memory :=
  {m with blocks := m.blocks.setIfInBounds j b}

structure Extension where
  apply : Memory → Memory
  cost : Nat
  size : ∀ m, (apply m).blocks.size = m.blocks.size + cost
  prior : ∀ m j, j < m.blocks.size → (apply m).blocks[j]? = m.blocks[j]?
  runtime : ∀ m, m.constantFloor = none → (apply m).constantFloor = none
  commute : ∀ m j b, j < m.blocks.size → overwrite (apply m) j b = apply (overwrite m j b)

namespace Extension

def identity : Extension where
  apply m := m
  cost := 0
  size _ := rfl
  prior _ _ _ := rfl
  runtime _ := id
  commute _ _ _ _ := rfl

def thenDo (f g : Extension) : Extension where
  apply m := g.apply (f.apply m)
  cost := f.cost + g.cost
  size m := by rw [g.size,f.size,Nat.add_assoc]
  prior m j lt := (g.prior _ j (by rw [f.size]; omega)).trans (f.prior _ _ lt)
  runtime m rt := g.runtime _ (f.runtime _ rt)
  commute m j b lt := by rw [g.commute _ _ _ (by rw [f.size]; omega),f.commute _ _ _ lt]

def call (cls : String) (a : Addr) (arg : Arg) : Extension where
  apply := frame cls a arg
  cost := arg.cost
  size := MemberSlot.frameSize cls a arg
  prior m _ lt := Library.Method.prior lt
  runtime _ rt := by simpa [frame,scope,Memory.constantFloor,List.findSome?] using rt
  commute m j b lt := by
    have first : j < m.blocks.size + 1 := by omega
    have second : j < m.blocks.size + 1 + 1 := by omega
    cases arg <;> simp [frame,overwrite,Arg.attach,Array.setIfInBounds,Array.set_push,lt,first,second]

def scope : Extension where
  apply := Memory.enter
  cost := 0
  size _ := rfl
  prior _ _ _ := rfl
  runtime _ rt := by simpa [Memory.enter,Memory.constantFloor,List.findSome?] using rt
  commute _ _ _ _ := rfl

def holes (n : Nat) : Extension where
  apply m := padded m n
  cost := n
  size m := Object.holes_size _ _
  prior _ _ lt := Object.holes_at lt n
  runtime _ := id
  commute m j b lt := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have prior := congrArg Memory.blocks ih
      change (Object.holes m.blocks n).setIfInBounds j b =
        Object.holes (m.blocks.setIfInBounds j b) n at prior
      have bound : j < (Object.holes m.blocks n).size := by rw [Object.holes_size]; omega
      have bound' : j < (Object.holes m.blocks n).size + 1 := Nat.lt_succ_of_lt bound
      simp only [Array.setIfInBounds,bound,lt,↓reduceDIte] at prior
      simp [overwrite,padded,Object.holes,Array.setIfInBounds,Array.set_push,
        bound,bound',lt,prior]

variable {m : Memory} {a : Addr} {b : Block} {t : Ty} {g : Nat} {w z : Value}
  {arr : Bool} {n : Nat} {q : Option Nat}

theorem write (f : Extension) (h : Slot m a b g t .live w) (z : Value) :
    put (f.apply m) a b z = f.apply (put m a b z) :=
  f.commute _ _ _ (Array.getElem?_eq_some_iff.mp h.present).choose

theorem drop (f : Extension) (h : Disposable m arr t n q) :
    dropped (f.apply m) q = f.apply (dropped m q) := by
  cases q with
  | none => rfl
  | some j =>
    obtain ⟨_,a,_⟩ := h j rfl
    exact f.commute _ _ none (Array.getElem?_eq_some_iff.mp a.present).choose

theorem direct (f : Extension) {cls : String} (h : Direct m a b cls) :
    Direct (f.apply m) a b cls :=
  h.transport (f.prior _ _ (Array.getElem?_eq_some_iff.mp h.present).choose) (f.runtime _ h.runtime)

end Extension

structure FramedEffect (p : Program) (name : String) (a : Addr) (args : Stack)
    (m out : Memory) (v : Value) (n : Nat) : Prop where
  size : out.blocks.size = m.blocks.size
  run : ∀ f : Extension, FieldEffect p name a args (f.apply m) (f.apply out) v n

end Theseus.Framework

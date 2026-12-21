import SeekSchema

namespace Theseus.Tests.SeekSchema
open Framework Framework.Algorithm Applications.Seek Library Library.Search
open Logic Logic.Indexed Logic.Iter

variable [l : Labels] {d : Template} {δ : Symbols} {n : Names} {mode : Mode}
  {p : Program} {w : Window d} {m : Memory} {F : Nat → Memory}

/-- Each operation is interpreted at its own operand entry. For
    example the comparison includes current and consumes its cost
    once. Initialization here selects the pointer expression inside
    the braces. Allocation of the local belongs to the enclosing call. -/
structure Runs (p : Program) (w : Window d) (n : Names) (mode : Mode)
    (m : Memory) (F : Nat → Memory) : Prop where
  first : ∀ {u}, Bound w n u → Inputs w u →
    (startHole d n mode).Run p u (.ptr (w.owner.addr w.first)) u
  last : ∀ {u}, Bound w n u → Inputs w u →
    (stopHole d n mode).Run p u (.ptr (w.owner.addr w.last)) u
  more : ∀ i count, i ≤ w.last → (Method.padded (F i) count).blocks.size + mode.extra 2 ≤ 2^31 →
    (moreHole d n mode).Run p (Method.padded (F i) count)
      (boolean (i != w.last)) (Method.padded (Method.padded (F i) count) (mode.extra 2))
  current : ∀ i count, i < w.last → (Method.padded (F i) count).blocks.size + mode.extra 1 ≤ 2^31 →
    (currentHole d n mode).Run p (Method.padded (F i) count)
      (.loc (w.owner.addr i)) (Method.padded (Method.padded (F i) count) (mode.extra 1))
  compare : ∀ i count x xs, Suffix w m i (x::xs) →
    (Method.padded (F i) count).blocks.size + mode.extra 1 ≤ 2^31 →
    (comparison d n mode).Run p (Method.padded (F i) count)
      (boolean (x != w.key)) (Method.padded (Method.padded (F i) count) (mode.extra 1))
  advance : ∀ i count, i < w.last → (Method.padded (F i) count).blocks.size + mode.extra 1 ≤ 2^31 →
    ∃ v, (increment d n mode).Run p (Method.padded (F i) count).enter v
      (Method.padded (F (i+1)) (count + mode.extra 1)).enter
  observe : ∀ i count xs, Suffix w m i xs →
    (SeekSchema.observe d n mode).Run p (Method.padded (F i) count) (.num i)
      (Method.padded (F i) count)

theorem runs (ops : Operations p w n mode m F) : Runs p w n mode m F := by
  constructor
  · intro u bind inputs
    cases mode
    · exact ⟨.plain (bind.first inputs "37:19" "37:28"),rfl⟩
    · exact ⟨.plain (bind.first inputs "29:21" "29:30"),rfl⟩
  · intro u bind inputs
    cases mode
    · exact ⟨.plain (bind.last inputs "38:20" "38:29"),rfl⟩
    · exact ⟨.plain (bind.last inputs "30:22" "30:31"),rfl⟩
  · intro i c le room
    exact ⟨ops.more i c le room,Method.padded_size⟩
  · intro i c lt room
    exact ⟨ops.current i c lt room,Method.padded_size⟩
  · intro i c x xs data room
    exact ⟨mismatch (ops.inputs data) (ops.bound i).pad (ops.current i c data.more room),
      Method.padded_size⟩
  · intro i c lt room
    obtain ⟨v,go⟩ := ops.increment i c lt room
    refine ⟨v,go,?_⟩
    change (Method.padded (F (i+1)) (c + mode.extra 1)).blocks.size =
      (Method.padded (F i) c).blocks.size + mode.extra 1
    simp only [Method.padded_size,ops.size,Nat.add_assoc]
  · intro i c xs data
    have h := ops.inputs (count := c) data
    exact ⟨.plain ((ops.bound i).pad.result h.toInputs h.span.firstValid.bound (ops.read i c)),rfl⟩

theorem dictionaries (fresh : δ.Fresh) (c : ∀ a, Algorithm.Checked p (schema d δ a))
    (layout : Layout d) (inputs : Inputs w m)
    (space : m.blocks.size + mode.width ≤ 2^31) :
    ∃ f, Operations p w (δ.locals mode) mode m f ∧ Runs p w (δ.locals mode) mode m f := by
  cases mode with
  | raw =>
    have ops := Raw.dictionary (p := p) inputs (fresh.locals .raw) space
    exact ⟨_,ops,runs ops⟩
  | object =>
    have ops := Objects.dictionary (recover fresh c) layout inputs (fresh.locals .object) space
    exact ⟨_,ops,runs ops⟩

/-- The operand result is usable only at this actual selected expression
    and when the cursor lies strictly inside the range. -/
theorem checkedRead (c : Algorithm.Checked p (schema d δ mode))
    (laws : Runs p w (δ.locals mode) mode m F) (fn : Definition p)
    (key : fn.key = d.fn mode) (i count : Nat) (lt : i < w.last)
    (room : (Method.padded (F i) count).blocks.size + mode.extra 1 ≤ 2^31)
    {e : Expr} (read : (Occurrence.Node.stmt fn.fn.body).atPath [2,0,1,0,0] = some (.expr e)) :
    let pre := Method.padded (F i) count
    let post := Method.padded pre (mode.extra 1)
    OrdinaryEval p e pre (.loc (w.owner.addr i)) post ∧
      post.blocks.size = pre.blocks.size + mode.extra 1 :=
  c.applyAt fn key (currentHole d (δ.locals mode) mode) (by simp [schema,holes])
    (laws.current i count lt room) read

end Theseus.Tests.SeekSchema

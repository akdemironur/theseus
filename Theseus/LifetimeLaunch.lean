import Theseus.LifetimeSite

/-! Parameterless construction in the checked class syntax. The generated
constructor identifiers select ordinary constructors in the core. -/

namespace Theseus.Lifetime

private theorem ctor_regular (n : String) : ctorFn (ctor n) = ctor n := by
  simp only [ctorFn, ctor, String.toList_append]
  rfl

private theorem ctor_named (n : String) : (ctorFn (ctor n)).isEmpty = false := by
  rw [ctor_regular]
  simp [String.isEmpty_eq_false_iff, ctor, String.append_eq_empty_iff]

private theorem ctor_code (n : String) :
    ctorCode (info n) (ctor n) [] = [.construct (info n) (ctor n) []] := by
  have ne : ctor n ≠ "zero" := by
    intro eq
    have bad := congrArg String.toList eq
    simp only [ctor, String.toList_append] at bad
    exact (by decide : 'C' ≠ 'z') (List.cons.inj
      (show 'C' :: '.' :: n.toList = ['z','e','r','o'] from bad)).1
  have no : (ctor n).startsWith "zero:" = false := by
    rw [String.startsWith_string_eq_false_iff, ctor, String.toList_append]
    change ¬(['z','e','r','o',':'] <+: 'C' :: '.' :: n.toList)
    simp
  simp [ctorCode, ne, no]

/-- Reserve direct member identities, bind the receiver and enter the
constructor's sequence. The old queue and the whole parent path survive. -/
theorem launch {p : Program} {allow : Bool} {g a : Addr} {b : Block} {m : Memory}
    {s : Scope} {ss : List Scope} {k : Code} {q : Queue} {c : Class}
    (cls : CheckedClass p allow c) (w : World p g m q) (site : Site m c.name a b s ss k)
    (later : g.block < a.block) (room : m.blocks.size + c.members.length + 1 ≤ 2^31)
    (next : ∀ out fs bytes j, World p g out q →
      Active out c.name a (opened b fs bytes) j (claim b a s :: ss) →
      Slots out a m.blocks.size c.members fs → j = m.blocks.size + c.members.length →
      out.blocks.size = j + 1 →
      (∀ i, i < m.blocks.size → i ≠ a.block → out.blocks[i]? = m.blocks[i]?) →
      Safe p false q (.live (bodyCode c.members c.fail ++ callTail c.name a k) [] out)) :
    Safe p false q (.live (.eval (make c.name) :: k) [] m) := by
  have nz : a.block ≠ 0 := by omega
  obtain ⟨mid, fs, bytes, begun, count, sc, owner, slots, frame⟩ :=
    begin_fresh site.present nz site.index site.size site.gen site.ty site.phase site.scopes
      site.owned cls.plain cls.layout (by omega)
  change mid.blocks[a.block]? = some (some (opened b fs bytes)) at owner
  let out := callFrame mid c.name a
  have earlier := (Array.getElem?_eq_some_iff.mp site.present).choose
  have old (i : Nat) (h : i < mid.blocks.size) : out.blocks[i]? = mid.blocks[i]? := by
    simp [out, callFrame, Array.getElem?_push, Nat.ne_of_lt h]
  have keep (i : Nat) (h : i < m.blocks.size) (ne : i ≠ a.block) :
      out.blocks[i]? = m.blocks[i]? :=
    (old i (by omega)).trans (frame i h ne)
  have runtime : mid.inConstant = false := by
    have eq : mid.inConstant = m.inConstant := by
      simp only [Memory.inConstant, Memory.constantFloor, sc, site.scopes]
      split <;> rfl
    exact eq.trans w.runtime
  have lookup : mid.lookup "g" = m.lookup "g" := by
    by_cases auto : b.storage = .auto <;> simp only [Memory.lookup, sc, site.scopes, auto, ↓reduceIte] <;> rfl
  have pending : Pending out q := by
    apply w.pending.preserve
    intro x mem
    have here := w.pending.get x mem
    have ne : x.addr.block ≠ a.block := by
      intro eq
      rw [eq, site.present] at here
      have live := (w.pending.valid x mem).2.2.2.1
      have eqB : b = x.block := Option.some.inj (Option.some.inj here)
      rw [← eqB, site.phase] at live
      contradiction
    exact (keep _ (Array.getElem?_eq_some_iff.mp here).choose ne).trans here
  have current := (old _ (by omega : a.block < mid.blocks.size)).trans owner
  have active : Active out c.name a (opened b fs bytes) mid.blocks.size (claim b a s :: ss) :=
    ⟨by simp [out, callFrame, sc, claim], by simp [out, callFrame], current, by omega,
      site.index, site.size, rfl, site.plain, rfl,
      site.chain.update site.present current rfl (fun i lt => keep i (by omega) (by omega))⟩
  have shared : Shared g out := by
    obtain ⟨valid, ix, v, present, props⟩ := w.shared
    exact ⟨valid, ix, v, (keep _ (by omega) (by omega)).trans present, props⟩
  have world : World p g out q := by
    have h := w.heap.open site.present ⟨c.name,site.ty⟩ site.empty owner
      (by constructor <;> rfl) slots count frame
    exact ⟨shared, lookup.trans w.lookup, runtime, w.helperFn, pending, w.apart,
      h.push rfl (by simp [IsRecord,thisBlock])⟩
  have fields : ∀ f ∈ c.record.fields, ∃ t, f.ty = .record t := by
    intro f mem
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨t, rfl⟩
  have call : launchCtor p (info c.name) (ctor c.name) [] k [] m false =
      .live (.exec c.body :: callTail c.name a k) [] out := by
    have launch := launch_ctor (i := info c.name) (body := c.body) [] rfl cls.record fields
      (ctor_named c.name) (by rw [ctor_regular]; exact cls.construct)
      site.fresh site.site site.arr site.base site.pre site.dest begun runtime (by omega)
      nz owner (by simp [opened, site.index, site.size]) site.plain site.single site.ty rfl
    rw [ctor_regular] at launch
    exact launch
  refine .silent w.protect .construct rfl rfl ?_
  change Safe p false q (.live (ctorCode (info c.name) (ctor c.name) [] ++ k) [] m)
  rw [ctor_code]
  refine .silent w.protect (.beginCtor (launchCtor_iff.mpr call)) rfl
    ⟨a, b, _, _, _, _, site.dest, site.present, site.phase, site.ty,
      rfl, current, rfl, rfl, rfl, rfl, site.due⟩ ?_
  refine .silent world.protect .seq rfl rfl ?_
  have result := next out fs bytes mid.blocks.size world active
    (slots.frame (fun i _ lt => old i (by omega))) count (by simp [out, callFrame]) keep
  simpa [bodyCode, List.map_map, Function.comp_def] using result

end Theseus.Lifetime

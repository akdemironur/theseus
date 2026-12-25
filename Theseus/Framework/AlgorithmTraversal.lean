import Theseus.Framework.AlgorithmBranch

/-! An open traversal proof. The counter bounds reserve one unit of
signed headroom per unseen element. Every true guard consumes one
element, regardless of equality. The cursor slot can change repeatedly
but all other caller inventory entries survive every step. -/
namespace Theseus.Framework.Algorithm.Count
open Library Logic Logic.Indexed

variable {p : Program} {d : Dict} {w : Range d} {m out : Memory} {i n paid : Nat} {c : Block}
  {k : Code} {vs : Stack} {xs : List Int} {x : Int}

structure Final (w : Range d) (m out : Memory) : Prop where
  ends : ∃ b, Ready w out w.last b
  change : Changes m out 0 (· = w.it.field.block)
  frame : ExceptKey (cellKey w.it.field) (Indexed.Valid m) (Indexed.Valid out)

theorem Ready.extend (h : Ready w m i c) (done : Final w (moved w m i c) out) : Final w m out :=
  ⟨done.ends,h.effect.trans done.change,fun j e ne v =>
    done.frame _ _ ne (h.pointer.preserves _ j e ne v)⟩

abbrev choose (d : Dict) (k : Code) : Code :=
  .choose d.more.info (loopBody d.more d.body .skip) [] :: k

private theorem counted (key x : Int) (xs : List Int) (n : Nat) :
    n + (x::xs).count key = n + delta x key + xs.count key := by
  by_cases hit : x = key
  · subst x; simp [delta]; omega
  · simp [delta,hit]

theorem Operations.traverse (ops : Operations p d) (ok : Accepted p d)
    (h : Suffix w m i xs c)
    (small : n + xs.length ≤ 2147483647)
    (space : m.blocks.size + 2 + paid + d.charge xs.length ≤ 2^31)
    (phase : Object.Ordinary k) :
    ∃ out, Final w m out ∧
      To p (.live (code d ++ k) vs (state w m n paid))
        (.live k vs (state w out (n + xs.count w.key) (paid + d.charge xs.length))) := by
  induction xs generalizing m i c n paid with
  | nil =>
    have eq : i = w.last := h.length
    subst i
    have enough : (state w m n paid).blocks.size + d.mode.extra 1 ≤ 2^31 := by
      rw [size]
      exact space
    have test := (ops.more h.toReady.insideFrame ok.bound enough).eval (choose d k) vs phase
    rw [bne_self_eq_false,show Method.padded (state w m n paid) (d.mode.extra 1) =
      state w m n (paid+d.mode.extra 1) from Method.padded_add] at test
    refine ⟨m,⟨⟨c,h.toReady⟩,Changes.refl _ _,fun _ _ _ v => v⟩,?_⟩
    exact test.trans (To.choose (b := false) rfl)
  | cons x xs ih =>
    rw [List.length_cons,d.charge_succ] at space
    rw [List.length_cons] at small
    let a := d.mode.extra 1
    let used := paid + a + a + a
    have enough : (state w m n paid).blocks.size + a ≤ 2^31 := by rw [size]; unfold a; omega
    have test := (ops.more h.toReady.insideFrame ok.bound enough).eval (choose d k) vs phase
    rw [bne_iff_ne.mpr (Nat.ne_of_lt h.more),show Method.padded (state w m n paid) a =
      state w m n (paid+a) from Method.padded_add] at test
    have safe : Fits ((n : Int)+1) := by unfold Fits; omega
    have step := ops.body (paid := paid+a) (k := .again d.more d.body .skip :: k)
      (vs := vs) ok h safe (by unfold a; omega) phase
    have small' : n + delta x w.key + xs.length ≤ 2147483647 := by
      unfold delta; split <;> omega
    have space' : (moved w m i c).blocks.size + 2 + used + d.charge xs.length ≤ 2^31 := by
      rw [h.effect.size]
      unfold used a
      omega
    obtain ⟨out,done,rest⟩ := ih h.step small' space'
    refine ⟨out,h.extend done,?_⟩
    rw [counted,List.length_cons,d.charge_succ,
      show paid + (a + a + a + d.charge xs.length) = used + d.charge xs.length by
        unfold used; omega]
    refine test.trans ((To.choose (b := true) rfl).trans (step.trans ?_))
    refine To.step (u := .live (.exec .skip :: code d ++ k) vs
      (state w (moved w m i c) (n + delta x w.key) used)) rfl rfl ?_
    exact (Exec.skip _ _).trans rest

/-- The bound is independent of the hit pattern. Return, local cleanup
and parameter cleanup are part of the same endpoint and exact charge. -/
theorem Operations.invoke {info : Info} {stack : Stack} {order : List Nat}
    (ops : Operations p d) (ok : Accepted p d) (h : Suffix w m w.first xs c)
    (small : xs.length ≤ 2147483647) (space : m.blocks.size + d.slots xs.length ≤ 2^31)
    (phase : Object.Ordinary k)
    (hd : gather order stack = ([.loc w.it.loc,.loc w.stop.loc,.num w.key],vs)) :
    ∃ out, Final w m out ∧
      To p (.live (.invoke info d.name order :: k) stack m)
        (.live k (.num (xs.count w.key) :: vs) (Method.padded out (d.slots xs.length))) := by
  unfold Dict.slots at space
  obtain ⟨out,done,run⟩ := ops.traverse (vs := vs) (k := tail d k) (paid := 0) (n := 0)
    ok h (by omega) (by omega) phase
  rw [Nat.zero_add,Nat.zero_add] at run
  obtain ⟨_,last⟩ := done.ends
  exact ⟨out,done,(ok.launch h.toReady (by omega) hd).trans (run.trans (last.finish phase))⟩

end Theseus.Framework.Algorithm.Count

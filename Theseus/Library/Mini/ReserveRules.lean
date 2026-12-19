import Theseus.Library.Mini.ReserveErrors

/-! The three-way contract of reserve, including a full growth proof
from the linked definition with no caller choice of allocation outcome. -/
namespace Theseus.Library.Mini.Reserve
open Logic Logic.Indexed Iris

variable {p : Program} {m : Memory} {s : Site} {q : State} {n : Int}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}

theorem prepare (link : Header.Linked library p) (h : Ready m s q)
    (small : n ≤ limit) (grow : n > q.cap)
    (hd : gather order stack = ([.ptr s.loc,.num n],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+2 ≤ 2^31) :
    To p (.live (.invoke i reserveName order :: k) stack m)
      (.live (.eval Source.copyCall :: .drop :: tail reserveName k) vs (inner m s "d28" n)) := by
  let arg := Method.Arg.val "d28" n
  let mem := localMem s arg m
  have test : Eval p Source.copyTest mem (boolean (n > (q.cap : Int))) mem :=
    Eval.binary (x := n) (y := q.cap) (Method.val h.runtime)
      ((h.vector.inside (arg := arg) (by change "d28" ≠ "this"; decide)).loadCapacity _)
      rfl rfl rfl rfl
  rw [decide_eq_true grow] at test
  refine (Method.enter_checked (arg := arg) (cls := cls) (code := .seq [.block Source.reserveBody])
    (result := .void) (barrier := false) rfl (Source.reserve_def link)
    (ordinary _ _) h.runtime room trivial h.layout.vector.direct.mostDerived
    (h.layout.vector.direct.checkCall (.inl rfl)) h.layout.vector.direct.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine (length_ok h small "122:9" "122:13" "122:22" "122:28" "d28" _ _).trans ?_
  exact (select test).trans (Arguments.block.trans (Segment.one rfl rfl))

theorem implementation (link : Header.Linked library p) : Spec p concrete concretePlan := by
  intro γ m s q b n k vs live valid legal guarded _ ordinary safe room i order stack hd
  refine Rule.inspect (usingPlan.read (m := m) (s := s) (q := q) (b := b) live valid) ?_
  rintro ⟨h,plan⟩
  unfold post
  split
  · exact excessive link false h plan (by omega) hd ordinary safe (by omega)
  split
  · rename_i small grow
    have cap := value (id := "d28") (n := n) (p := p) h "123:32"
    have bound := h.layout.legal.space
    refine Wrapper.call (i := Source.info "123:18" .void) (rest := tail reserveName k)
      (a := Source.addr "123:18" ty (Source.self "123:18")) (x := Source.readVar "123:32" "d28")
      (y := Source.null "123:35" ptrTy) link h plan legal guarded trivial (by omega) (by omega)
      (by change q.size + 0 ≤ _; omega) room (frame (id := "d28") (n := n) h)
      (prepare link h (by omega) grow hd ordinary (by omega)) (receiver h (by decide) _) ?_
      (Eval.cast Eval.lit (by decide) rfl) (fun u v => ordinary u v) (fun j => safe j) cleanup
    simpa only [Int.toNat_of_nonneg (show 0 ≤ n by omega)] using cap
  · exact short link false h plan (by omega) hd ordinary (by omega)

end Theseus.Library.Mini.Reserve

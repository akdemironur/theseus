import Theseus.Library.Mini.Read

/-! Reserve requests at or below the current capacity. Negative signed
requests are covered by the same source comparison. The allocation plan
is a frame, so even zero allocation credit is admissible. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris

structure NoGrowth (p : Program) (v : View) : Prop where
  copy : ∀ {s q} {n : Int}, Fits n → n ≤ q.cap →
    Getter p v s q reserveName [.num n] .unit 2
  move : ∀ {s q} {n : Int}, Fits n → n ≤ q.cap →
    Getter p v s q reserveMoveName [.num n] .unit 2

variable {v : View} {p : Program} {γ : GName} {s : Site} {q : State} {m : Memory}
  {self arg : Expr} {n : Int} {k : Code} {vs : Stack} {i : Info}

theorem NoGrowth.apply (spec : NoGrowth p v) (move : Bool) (live : v.live s q m)
    (receiver : Eval p self m (.ptr s.loc) m) (count : Eval p arg m (.num n) m)
    (fits : Fits n) (le : n ≤ q.cap) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 2 ≤ 2^31) :
    Read γ p v s q m (.call i (if move then reserveMoveName else reserveName) [self,arg])
      .unit 2 k vs := by
  cases move
  · exact Read.finish ((spec.copy fits le _).unary receiver count ordinary live room)
  · exact Read.finish ((spec.move fits le _).unary receiver count ordinary live room)

end Theseus.Library.Mini

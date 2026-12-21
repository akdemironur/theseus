import EmptyChecks
namespace EmptyChecks
open Theseus Logic Framework.Buffer.Mutable

variable {p : Program} {s t : State} {w r : Word} {x y : Int} {a b : Memory}

/-- A further step on an empty continuation finishes the whole machine.
    It cannot reach a different live return state. -/
private theorem lastState (path : Segment p (.live [] [.num x] a) (.live [] [.num y] b) w) :
    x = y ∧ a = b := by
  cases path with
  | refl => exact ⟨rfl,rfl⟩
  | next _ branches => cases branches _ .finish

private theorem agree (left : Segment p s t w) (target : t = .live [] [.num x] a)
    (right : Segment p s (.live [] [.num y] b) r) : x = y ∧ a = b := by
  induction left generalizing r with
  | refl =>
    rw [target] at right
    exact lastState right
  | @next code stack m _ _ _ log branches ih =>
    cases right with
    | refl =>
      rw [target] at branches
      obtain ⟨val,mem⟩ := lastState (Segment.next log branches)
      exact ⟨val.symm,mem.symm⟩
    | next _ next =>
      obtain ⟨state,step⟩ := live_progress p code stack m
      exact ih state step target (next state step)
theorem AtNull.unique {fn : String} {n m : Nat} {order : List Nat} {args : Int → Stack}
    (left : AtNull p fn n order args x) (right : AtNull p fn m order args y) (i : Info) :
    x = y ∧ n = m := by
  obtain ⟨a,ha,_,one⟩ := left 0 i [] []
  obtain ⟨b,hb,_,two⟩ := right 0 i [] []
  obtain ⟨val,rfl⟩ := agree one rfl two
  exact ⟨val,Nat.add_left_cancel (ha.size.symm.trans hb.size)⟩

theorem wrongEmpty (i : Info) :
    ¬ AtNull Demo.program "_Z11count_equalPKiii" 5 [2,0,1]
      (fun x => [.num 0,.ptr Addr.null,.num x]) 1 :=
  fun h => absurd (countAtNull.unique h i).1 (by decide)

theorem wrongSlots (i : Info) {n : Nat} (wrong : n ≠ 6) :
    ¬ AtNull Demo.program "_Z11lower_boundPKiii" n [0,1,2]
      (fun x => [.num x,.num 0,.ptr Addr.null]) 0 :=
  fun h => wrong (h.unique lowerAtNull i).2

theorem wrongDefault (i : Info) :
    ¬ AtNull Demo.Transfer.program "_Z7uniformiiPKi" 5 [0,1,2]
      (fun x => [.ptr Addr.null,.num x,.num 0]) 0 :=
  fun h => absurd (uniformAtNull.unique h i).1 (by decide)

#print axioms wrongEmpty
#print axioms wrongSlots
#print axioms wrongDefault

end EmptyChecks

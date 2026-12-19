import Theseus.Applications.ChainCallerAction

/-! The output argument is writable on a hit and unchanged on a miss.
Either slot can precede the other in the enclosing scope. -/
noncomputable section
namespace Theseus.Applications.Lists
open Logic Logic.Indexed Library Library.IntList Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {V : View} {p : Program} {m mid out : Memory} {s : Site} {xs : List Node}
  {n j z : Nat} {x y old : Int} {i l o t : Info} {id arg pos : String} {e : Expr}
  {γ : GName} {rest : List Scope} {k : Code} {vs : Stack} {us ws rs : List Binding}
variable {before after saved : List Binding}

def popped (j : Nat) (old : Int) := IntList.Action.pop ⟨j,0⟩ 0 old

theorem maintained (cell : Cell m j) (outside : ¬footprint s xs j)
    (change : Effect m out s xs (popped j old)) : Cell out j := by
  obtain ⟨b,live,simple⟩ := cell.live
  have frame : ¬(popped j old).reclaimed xs j := by
    cases xs with
    | nil => exact fun h => h
    | cons => exact fun h => outside (.inr (inside_cons.mpr (.inl h)))
  obtain ⟨_,present⟩ := change.shape j b live frame
  exact ⟨⟨_,present,simple⟩,change.dead 0 cell.zero,
    by simpa [Memory.constantFloor,change.scopes] using cell.runtime⟩

theorem pop (invoke : Invoke p V)
    (first : Focus id (.chain s xs) (.chain s xs.tail) us before after ws)
    (second : Focus arg (.output arg j old) (.output arg j ((values xs).headD old)) before rs rs after)
    (dest : Focus arg (.output arg j old) (.output arg j old) us saved saved us)
    (names : (table V).scope us = (table V).scope ws)
    (disjoint : (table V).separate ws) (order : (table V).ordered ws)
    (space : n + (popped j old).cost xs ≤ 2^31) :
    Expression (table V).book p us n
      (.call i popName [recv id pos l,.var t arg]) (boolean (!xs.isEmpty)) ws
      ((popped j old).cost xs) := by
  intro m rest γ k vs ok ordinary
  have start := first.before.trans (.cons _ second.before)
  have finish := first.after.trans (.cons _ second.after)
  have live : V.live m s xs := Table.extract start ok
  have current : Cell m j := ok.live _ (start.mem_iff.mpr (.tail _ (.head _)))
  let newOutput := Binding.output arg j ((values xs).headD old)
  refine Table.transact (old := [.chain s xs,.output arg j old])
    (new := [.chain s xs.tail,newOutput]) (zs := rs) ok start finish disjoint order ?_
  intro sep
  have pair := (List.pairwise_cons.mp sep).1 _ (.head _)
  have outside : ¬footprint s xs j := fun w => pair j (Binding.owns.mpr w) (.head _)
  have rule := invoke (popped j old) γ m s xs k vs ordinary live outside (by rwa [ok.size])
  have call := rule.unary (i := i) (self := recv id pos l) (arg := .var t arg)
    (receiver ok live first) (Eval.var (Table.accessed ok dest))
  refine Rule.consequence (call.frame (owner γ j .auto .int 1)) ?_ ?_
  · simp only [Table.bundle,table,output,popped,IntList.Action.input]
    iintro ⟨R,⟨O,X⟩,-⟩
    iframe
  intro exit out ev
  dsimp only [Table.effect,IntList.post,popped,IntList.Action.next,IntList.Action.output]
  iintro ⟨⟨%facts,R,Y⟩,O⟩
  obtain ⟨rfl,rfl,active,change⟩ := facts
  have cell := maintained current outside change
  isplitl []
  · ipureintro
    have scope : m.scopes = (table V).scope us :: rest := ok.scopes
    rw [names] at scope
    refine ⟨rfl,rfl,change.scopes.trans scope,cell.runtime,
      patch (us := [.output arg j old]) (ws := [newOutput]) ok.size change active ?_ ?_ ?_⟩
    · intro a h
      obtain rfl := List.mem_singleton.mp h
      exact cell
    · intro z extra
      exact ⟨_,.head _,List.mem_singleton.mpr extra⟩
    · rintro z ⟨a,mem,owned⟩
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_,.head _,owned⟩
  simp only [Table.bundle,table,output,newOutput]
  iframe

end Theseus.Applications.Lists

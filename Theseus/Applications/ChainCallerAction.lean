import Theseus.Applications.ChainCallerEntry

/-! Lift arbitrary action effects through a lexical edit. The node list
is symbolic, including allocation identities and integer arguments. -/
noncomputable section
namespace Theseus.Applications.Lists
open Logic Logic.Indexed Library Library.IntList Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {V : View} {p : Program} {m mid out : Memory} {s : Site} {xs : List Node}
  {n j z : Nat} {x y old : Int} {i l o t : Info} {id arg pos : String} {e : Expr}
  {γ : GName} {rest : List Scope} {k : Code} {vs : Stack} {us ws rs : List Binding}
variable {op : IntList.Action}

def updated (op : IntList.Action) (n : Nat) (xs : List Node) : List Node :=
  match op with
  | .empty => xs
  | .push x => ⟨n+2,x⟩ :: xs
  | .pop .. => xs.tail
  | .reverse => xs.reverse
  | .clear => []

theorem update (size : m.blocks.size = n) :
    op.next m xs = updated op n xs := by
  subst n
  cases op <;> rfl

theorem remains (prior : footprint s xs j) (paid : ¬op.reclaimed xs j) :
    footprint s (op.next m xs) j := by
  rcases prior with active|mem
  · exact .inl active
  right
  cases op with
  | empty => exact mem
  | push => exact inside_cons.mpr (.inr mem)
  | pop =>
    cases xs with
    | nil => exact (inside_nil mem).elim
    | cons => exact (inside_cons.mp mem).resolve_left paid
  | reverse => exact inside_reverse.mpr mem
  | clear => exact (paid mem).elim

theorem patch (size : m.blocks.size = n) (change : Effect m out s xs op)
    (live : V.live out s (op.next m xs)) (valid : ∀ a ∈ ws, (table V).valid out a)
    (extra : ∀ j, op.extra j → (table V).book.owns us j)
    (kept : ∀ j, (table V).book.owns us j → (table V).book.owns ws j) :
    Patch (table V).book (.chain s xs :: us) (.chain s (updated op n xs) :: ws)
      m out (op.cost xs) := by
  rw [← update size]
  refine ⟨?_,change.size,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact live
    exact valid _ h
  · intro j lt outside
    refine change.same j lt (fun w => outside ⟨_,.head _,Binding.owns.mpr w⟩) ?_
    intro h
    obtain ⟨a,member,part⟩ := extra j h
    exact outside ⟨a,.tail _ member,part⟩
  · rintro j ⟨a,ha,own⟩
    rcases List.mem_cons.mp ha with rfl|h
    · by_cases released : op.reclaimed xs j
      · exact .inr (change.freed _ released)
      exact .inl ⟨_,.head _,Binding.owns.mpr (remains (Binding.owns.mp own) released)⟩
    obtain ⟨b,hb,owned⟩ := kept j ⟨a,h,own⟩
    exact .inl ⟨b,.tail _ hb,owned⟩
  · intro j b ge hb
    by_cases present : inside (op.next m xs) j
    · exact ⟨_,.head _,Binding.owns.mpr (.inr present)⟩
    cases hb.symm.trans (change.retired j ge (Array.getElem?_eq_some_iff.mp hb).choose present)

def recv (id : String) (pos : String) (l : Info) :=
  Expr.unary ⟨.ptr ty,.prvalue,pos⟩ "&" false (.var l id)

theorem receiver (ok : Frame (table V).book us rest n m) (live : V.live m s xs)
    {b : Binding} {bs cs : List Binding} (selected : Focus id (.chain s xs) b us bs cs ws) :
    Eval p (recv id pos l) m (.ptr s.loc) m :=
  Object.addressOf (Eval.var (Table.accessed ok selected)) (V.address live)

theorem simple (cut : Focus id (.chain s xs) (.chain s (updated op n xs)) us rs rs ws)
    (names : (table V).scope us = (table V).scope ws)
    (disjoint : (table V).separate ws) (order : (table V).ordered ws)
    (plain : ∀ j, ¬op.extra j)
    (input : ∀ γ, op.input γ = iprop(emp))
    (perform : ∀ {m rest} γ k vs, Frame (table V).book us rest n m → Object.Ordinary k →
      V.live m s xs →
      Rule γ p (.live (.eval e :: k) vs m) m iprop(V.own γ s xs ∗ op.input γ) k vs
        (IntList.post V γ m s xs op)) :
    Expression (table V).book p us n e (op.result xs) ws (op.cost xs) := by
  intro m rest γ k vs ok ordinary
  refine Table.transact (old := [.chain s xs]) (new := [.chain s (updated op n xs)]) (zs := rs)
    ok cut.before cut.after disjoint order ?_
  intro _
  have rule := perform γ k vs ok ordinary (Table.extract cut.before ok)
  rw [input] at rule
  refine Rule.consequence rule .rfl ?_
  intro exit out ev
  unfold IntList.post Table.effect
  iintro ⟨%facts,H,-⟩
  obtain ⟨rfl,rfl,live,change⟩ := facts
  isplitl []
  · ipureintro
    have sc : m.scopes = (table V).scope us :: rest := ok.scopes
    rw [names] at sc
    exact ⟨rfl,rfl,change.scopes.trans sc,V.runtime live,
      patch ok.size change live (by simp) (fun j h => (plain j h).elim) (fun _ h => h)⟩
  simp only [Table.bundle,table]
  rw [← update ok.size]
  iframe

theorem push (invoke : Invoke p V)
    (cut : Focus id (.chain s xs) (.chain s (⟨n+2,x⟩::xs)) us rs rs ws)
    (names : (table V).scope us = (table V).scope ws)
    (disjoint : (table V).separate ws) (order : (table V).ordered ws)
    (fit : Fits x) (space : n + 8 ≤ 2^31) :
    Expression (table V).book p us n
      (.call i pushName [recv id pos l,.lit ⟨.int,.prvalue,arg⟩ x]) .unit ws 8 := by
  refine simple (op := .push x) cut names disjoint order (fun _ h => h)
    (fun _ => rfl) ?_
  intro m rest γ k vs ok ordinary live
  have rule := invoke (.push x) γ m s xs k vs ordinary live fit (by rwa [ok.size])
  refine rule.unary (receiver ok live cut) ?_
  rw [← Indexed.Automatic.Site.literal_int arg fit]
  exact Eval.lit

theorem action (invoke : Invoke p V) (op : IntList.Action)
    (plain : ∀ j, ¬op.extra j) (input : ∀ γ, op.input γ = iprop(emp))
    (valid : op.valid s xs) (args : op.args s = [.ptr s.loc])
    (cut : Focus id (.chain s xs) (.chain s (updated op n xs)) us rs rs ws)
    (names : (table V).scope us = (table V).scope ws)
    (disjoint : (table V).separate ws) (order : (table V).ordered ws)
    (space : n + op.cost xs ≤ 2^31) :
    Expression (table V).book p us n (.call i op.name [recv id pos l])
      (op.result xs) ws (op.cost xs) := by
  refine simple (op := op) cut names disjoint order plain input ?_
  intro m rest γ k vs ok ordinary live
  have rule := invoke op γ m s xs k vs ordinary live valid (by rwa [ok.size])
  rw [args] at rule
  exact rule.nullary (receiver ok live cut)

theorem reverse (invoke : Invoke p V)
    (cut : Focus id (.chain s xs) (.chain s xs.reverse) us rs rs ws)
    (names : (table V).scope us = (table V).scope ws)
    (disjoint : (table V).separate ws) (order : (table V).ordered ws)
    (space : n + (xs.length + 2) ≤ 2^31) :
    Expression (table V).book p us n (.call i reverseName [recv id pos l]) .unit ws (xs.length + 2) :=
  action invoke .reverse (fun _ h => h) (fun _ => rfl) trivial rfl cut names disjoint order space

theorem clear (invoke : Invoke p V)
    (cut : Focus id (.chain s xs) (.chain s []) us rs rs ws)
    (names : (table V).scope us = (table V).scope ws)
    (disjoint : (table V).separate ws) (order : (table V).ordered ws)
    (space : n + (xs.length + 1) ≤ 2^31) :
    Expression (table V).book p us n (.call i clearName [recv id pos l]) .unit ws (xs.length + 1) :=
  action invoke .clear (fun _ h => h) (fun _ => rfl) trivial rfl cut names disjoint order space

theorem empty (invoke : Invoke p V)
    (cut : Focus id (.chain s xs) (.chain s xs) us rs rs ws)
    (names : (table V).scope us = (table V).scope ws)
    (disjoint : (table V).separate ws) (order : (table V).ordered ws)
    (space : n + 1 ≤ 2^31) :
    Expression (table V).book p us n (.call i emptyName
      [.unary ⟨.ptr ty,.prvalue,pos⟩ "&" false
        (.cast ⟨ty,.lvalue,arg⟩ "NoOp" (.var l id))]) (boolean xs.isEmpty) ws 1 := by
  refine simple (op := .empty) cut names disjoint order (fun _ h => h) (fun _ => rfl) ?_
  intro m rest γ k vs ok ordinary live
  have rule := invoke .empty γ m s xs k vs ordinary live trivial (by rwa [ok.size])
  refine rule.nullary (Object.addressOf ?_ (V.address live))
  exact Eval.cast (Eval.var (Table.accessed ok cut)) (by decide) rfl

end Theseus.Applications.Lists

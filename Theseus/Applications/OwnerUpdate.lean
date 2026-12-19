import Theseus.Applications.OwnerObserve

noncomputable section
namespace Theseus.Applications.Owning
open Logic Logic.Indexed Library Library.Unique Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {m mid : Memory} {rest : List Scope}
  {xs ys zs before after : List Item} {n a : Nat} {s d : Site} {h r : Holding}
  {x : Int} {i l o k u g : Info} {id src pos : String} {e : Expr}
  {code : Code} {stack : Stack}

theorem reset (ok : Frame (interface V) xs rest n m)
    (cut : Focus id ⟨s,h⟩ ⟨s,r⟩ xs zs zs ys) (names : lexical xs = lexical ys)
    (scopes : mid.scopes = m.scopes) (size : mid.blocks.size = m.blocks.size + a)
    (prior : ∀ j, j < m.blocks.size → mid.blocks[j]? = m.blocks[j]?)
    (extra : ∀ j, m.blocks.size ≤ j → j < mid.blocks.size → targetOf r = some j)
    (rule : Rule γ p (.live (.eval e :: code) stack m) m (V.own γ s h) code stack
      (replaced V γ mid s h r)) :
    Rule γ p (.live (.eval e :: code) stack m) m ((interface V).resources γ xs) code stack
      (result (interface V) ys rest (n+(a+2)) γ (.value .unit)) := by
  apply Rule.inspect (distinct (us := [⟨s,h⟩]) (ys := zs) ok cut.before)
  intro apart
  refine Rule.consequence (rule.frame (V.items γ zs)) (arrange V cut.before) ?_
  intro exit out w
  have back := arrange (γ := γ) V cut.after.symm
  rw [View.items] at back
  dsimp only [replaced,result,interface]
  iintro ⟨⟨%facts,H⟩,T⟩
  obtain ⟨rfl,rfl,live,post⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,replaceFrame ok cut.before cut.after names apart scopes size prior extra post live⟩
  iapply back $$ [$H $T]

theorem resetNew (call : Reset p V)
    (cut : Focus id ⟨s,h⟩ ⟨s,some (n,x)⟩ xs zs zs ys)
    (found : selected id s xs) (names : lexical xs = lexical ys)
    (type : o.ty = .ptr .int) (lit : l.ty = .int) (fits : Fits x) (space : n + 3 ≤ 2^31) :
    Expression (interface V) p xs n
      (.call i resetName [Unique.receiver pos u id,.newObj o none (some (.lit l x))])
      .unit ys 3 := by
  intro m rest γ code stack ok ordinary
  obtain ⟨rfl,bound⟩ := found
  have prior := valid ok cut.before
  have room : m.blocks.size + 3 ≤ 2^31 := by rwa [ok.size]
  have fresh := Dynamic.scalar_allocated x (m := m) ok.nz ok.runtime
  have rule := call.fresh (γ := γ) (i := i) (pos := pos) (u := u) (vs := stack) ordinary
    prior (lookup ok ⟨rfl,bound⟩) ok.runtime type (computed lit fits) room
  rw [ok.size] at rule
  refine reset (mid := Dynamic.install m (Dynamic.scalar x)) (a := 1) ok cut names rfl fresh.size fresh.prior ?_ rule
  intro j lo hi
  rw [fresh.size] at hi
  change some n = some j
  have := ok.size
  congr 1
  omega

theorem resetNull {z : Int} (call : Reset p V)
    (cut : Focus id ⟨s,h⟩ ⟨s,none⟩ xs zs zs ys)
    (found : selected id s xs) (names : lexical xs = lexical ys)
    (null : ∀ m, Eval p (.cast l "NullToPointer" (.lit o z)) m (.ptr .null) m) (space : n + 2 ≤ 2^31) :
    Expression (interface V) p xs n
      (.call i resetName [Unique.receiver pos u id,.cast l "NullToPointer" (.lit o z)]) .unit ys 2 := by
  intro m rest γ code stack ok ordinary
  obtain ⟨rfl,bound⟩ := found
  have rule := call.clear (γ := γ) (i := i) (pos := pos) (u := u) (vs := stack) ordinary
    (valid ok cut.before) (lookup ok ⟨rfl,bound⟩) (null _) (by rwa [ok.size])
  exact reset (a := 0) ok cut names rfl rfl (fun _ _ => rfl)
    (fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim) rule

theorem self (call : SelfAssign p V) (cut : Focus id ⟨s,h⟩ ⟨s,h⟩ xs zs zs xs)
    (found : selected id s xs) (left : l.ty = .ptr Unique.ty) (right : o.ty = Unique.ty)
    (space : n + 1 ≤ 2^31) :
    Expression (interface V) p xs n (.call i assignName
      [.unary l "&" false (.var k id),.cast o "NoOp" (.var u id)]) (.loc s.loc) xs 1 := by
  intro m rest γ code stack ok ordinary
  have bound := lookup ok found
  have live : V.valid m s h := valid ok cut.before
  have rule := (call γ m s h code stack ordinary live (by rwa [ok.size])).unary (i := i)
    (addr (l := k) bound live.1 left) (moved (l := u) bound right)
  refine Rule.consequence (rule.frame (V.items γ zs)) (arrange V cut.before) ?_
  intro exit out w
  have back := arrange (γ := γ) V cut.after.symm
  rw [View.items] at back
  dsimp only [unchanged,result,interface]
  iintro ⟨⟨%facts,H⟩,T⟩
  obtain ⟨rfl,rfl,_,post⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,stable ok post⟩
  iapply back $$ [$H $T]

theorem assign (call : Assign p V)
    (first : Focus id ⟨s,h⟩ ⟨s,r⟩ xs before after ys)
    (second : Focus src ⟨d,r⟩ ⟨d,none⟩ before zs zs after)
    (dst : selected id s xs) (source : selected src d xs)
    (names : lexical xs = lexical ys) (left : l.ty = .ptr Unique.ty) (right : o.ty = Unique.ty)
    (space : n + 5 ≤ 2^31) :
    Expression (interface V) p xs n (.call i assignName
      [.unary l "&" false (.var k id),.cast o "NoOp" (.var u src)]) (.loc s.loc) ys 5 := by
  intro m rest γ code stack ok ordinary
  have start := first.before.trans (.cons _ second.before)
  have finish := first.after.trans (.cons _ second.after)
  apply Rule.inspect (distinct (us := [⟨s,h⟩,⟨d,r⟩]) (ys := zs) ok start)
  intro apart
  have lhs : V.valid m s h := valid ok start
  have rhs : V.valid m d r := ok.live _ (start.mem_iff.mpr (.tail _ (.head _)))
  have rule := (call γ m s d h r code stack ordinary lhs rhs (by rwa [ok.size])).unary (i := i)
    (addr (l := k) (lookup ok dst) lhs.1 left) (moved (l := u) (lookup ok source) right)
  have take := arrange (γ := γ) V start
  have back := arrange (γ := γ) V finish.symm
  simp only [View.items] at take back
  refine Rule.consequence (rule.frame (V.items γ zs)) (take.trans ?_) ?_
  · iintro ⟨D,S,T⟩; iframe
  intro exit out w
  dsimp only [movedTo,result,interface]
  iintro ⟨⟨%facts,D,S⟩,T⟩
  obtain ⟨rfl,rfl,left',right',post⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,assignFrame ok start finish names apart post left' right'⟩
  iapply back
  iframe

end Theseus.Applications.Owning

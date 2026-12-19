import Theseus.Library.IntList.ClientStart

/-! Direct calls through either name. The client transfers no rights
to the other list when the selected receiver is updated. -/
noncomputable section
namespace Theseus.Library.IntList.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {m : Memory} {γ : GName} {s t : Site}
  {f : File} {r : Places} {old x : Int} {post : Logic.Post} {k : Code}
  {xs ys : List Node} {row j : Nat} {action : Action} {e : Expr} {F : Assertion}

theorem receiver (live : V.live m s xs) (name : m.lookup s.id = .ok (.loc s.loc))
    (pos : String) : Eval p (addr pos s.id) m (.ptr s.loc) m :=
  Object.addressOf (Eval.var name) (V.address live)

theorem literal (pos : String) (fit : Fits x) : Eval p (lit pos x) m (.num x) m := by
  rw [← Automatic.Site.literal_int pos fit]
  exact .lit

abbrev Update (γ : GName) (p : Program) (V : View) (m : Memory) (s : Site)
    (xs : List Node) (e : Expr) (k : Code) (action : Action) :=
  Rule γ p (.live (.eval e :: .drop :: k) [] m) m iprop(V.own γ s xs ∗ action.input γ)
    (.drop :: k) [] (IntList.post V γ m s xs action)

private theorem discard (pair : Pair V m j s t xs ys)
    (step : Update γ p V m s xs e k action)
    (empty : action.input γ = iprop(emp)) (only : ∀ i, ¬action.extra i)
    (next : ∀ out, Pair V out j s t (action.next m xs) ys → Effect m out s xs action →
      iprop(heap γ out ∗ V.own γ s (action.next m xs) ∗ V.own γ t ys ∗ F ⊢
        wp p (.live k [] out) [] post)) :
    heap γ m ∗ V.own γ s xs ∗ V.own γ t ys ∗ F ⊢
      wp p (.live (.exec (.eval e) :: k) [] m) [] post := by
  have enter : To p (.live (.exec (.eval e) :: k) [] m)
      (.live (.eval e :: .drop :: k) [] m) := Segment.one rfl rfl
  apply enter.wp
  refine BIBase.Entails.trans ?_ ((step.frame iprop(V.own γ t ys ∗ F)).use ?_)
  · rw [empty]
    iintro ⟨W,H,T⟩
    iframe
  intro result out ev
  dsimp only [IntList.post]
  iintro ⟨W,⟨%facts,H,-⟩,T,F⟩
  obtain ⟨rfl,rfl,active,effect⟩ := facts
  have pair' := pair.after active effect (fun i extra => (only i extra).elim)
  have drop : To p (.live (.drop :: k) [action.result xs] out) (.live k [] out) := Segment.one rfl rfl
  simp only [resume,List.append_nil]
  iapply drop.wp (next out pair' effect) $$ [$W $H $T $F]

private theorem left (c : Context V m f r xs ys)
    (step : Update γ p V m (r.a f) xs e k action)
    (empty : action.input γ = iprop(emp)) (only : ∀ i, ¬action.extra i)
    (next : ∀ out, Context V out f r (action.next m xs) ys →
      out.blocks.size = m.blocks.size + action.cost xs →
      Goal p V γ out f r (action.next m xs) ys old k post) :
    Goal p V γ m f r xs ys old (.exec (.eval e) :: k) post :=
  discard c.pair step empty only (fun _ pair effect =>
    next _ ⟨pair,c.distinct,effect.scopes.trans c.scopes⟩ effect.size)

theorem push_left (spec : Spec p V) (c : Context V m f r xs ys) (fit : Fits x)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 8 ≤ 2^31)
    (next : ∀ out, Context V out f r ((Action.push x).next m xs) ys →
      out.blocks.size = m.blocks.size + 8 →
      Goal p V γ out f r ((Action.push x).next m xs) ys old k post) :
    Goal p V γ m f r xs ys old (.exec (f.push row f.a x) :: k) post := by
  have entry := spec.invoke (.push x) γ m (r.a f) xs (.drop :: k) [] ordinary c.pair.left fit room
  exact left c (entry.unary (receiver c.pair.left c.first (f.pos row 3))
    (literal (f.pos row 16) fit)) rfl (fun _ e => e) next

theorem push_right (spec : Spec p V) (c : Context V m f r xs ys) (fit : Fits x)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 8 ≤ 2^31)
    (next : ∀ out, Context V out f r xs ((Action.push x).next m ys) →
      out.blocks.size = m.blocks.size + 8 →
      Goal p V γ out f r xs ((Action.push x).next m ys) old k post) :
    Goal p V γ m f r xs ys old (.exec (f.push row f.b x) :: k) post := by
  have entry := spec.invoke (.push x) γ m (r.b f) ys (.drop :: k) [] ordinary c.pair.right fit room
  have step := entry.unary (i := info .void (f.pos row 3))
    (receiver c.pair.right c.second (f.pos row 3)) (literal (f.pos row 16) fit)
  have useRight := discard (F := iprop(owner γ r.result .auto .int 1 ∗ integer γ r.out 0 old))
    (post := post) c.pair.swap step rfl (fun _ e => e) (fun out pair effect => by
      have cont := next out ⟨pair.swap,c.distinct,effect.scopes.trans c.scopes⟩ effect.size
      unfold Goal at cont
      iintro ⟨W,H,T,F⟩
      iapply cont $$ [$W $T $H $F])
  unfold Goal File.push
  dsimp only [Places.b,Action.name] at useRight ⊢
  iintro ⟨W,H,T,F⟩
  iapply useRight $$ [$W $T $H $F]

theorem reverse (spec : Spec p V) (c : Context V m f r xs ys)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + (xs.length+2) ≤ 2^31)
    (next : ∀ out, Context V out f r xs.reverse ys →
      out.blocks.size = m.blocks.size + (xs.length+2) →
      Goal p V γ out f r xs.reverse ys old k post) :
    Goal p V γ m f r xs ys old (.exec (f.unit row reverseName) :: k) post := by
  have entry := spec.invoke .reverse γ m (r.a f) xs (.drop :: k) [] ordinary c.pair.left trivial room
  exact left c (entry.nullary (receiver c.pair.left c.first (f.pos row 3))) rfl (fun _ e => e) next

theorem clear (spec : Spec p V) (c : Context V m f r xs ys)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + (xs.length+1) ≤ 2^31)
    (next : ∀ out, Context V out f r [] ys →
      out.blocks.size = m.blocks.size + (xs.length+1) → Goal p V γ out f r [] ys old k post) :
    Goal p V γ m f r xs ys old (.exec (f.unit row clearName) :: k) post := by
  have entry := spec.invoke .clear γ m (r.a f) xs (.drop :: k) [] ordinary c.pair.left trivial room
  exact left c (entry.nullary (receiver c.pair.left c.first (f.pos row 3))) rfl (fun _ e => e) next

end Theseus.Library.IntList.Caller

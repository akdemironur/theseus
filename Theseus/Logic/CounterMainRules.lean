import Theseus.Logic.CounterLayout
import Theseus.Logic.ProofMode

/-! Linking the source declarations to their local rules. Neither an
implementation of the methods nor a proof of advance is in scope. -/
noncomputable section
namespace Theseus.Logic.Counter.Main
open Object Iris Iris.BI Guard
local bi (IProp CppGF)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

variable {γ : GName} {Φ : Post} {R : Assertion} {n m z : Int}

theorem begin_main
    (proof : world γ first.before ⊢ wp counter (.live (start 0) [] first.before) [] Φ) :
    initialWorld γ (initial counter) ⊢ wp counter (initial counter) [] Φ := by
  have shift : world γ {} ⊢ world γ first.before :=
    world_transfer (fun _ _ _ h => h.transport rfl rfl)
  exact shift.trans (To.wp entry proof)

/-- Apply the declaration contract and pass the new field permission
alongside the caller's entire frame. -/
theorem construct_local (ctor : CtorSpec) (f : Fresh) (i : Info) (e : Expr)
    (type : i.ty = ty) (arg : Eval counter e f.destination (.num n) f.destination)
    (fits : Fits n) {k : Code}
    (next : world γ (f.after n) ∗ R ∗ CounterRep γ f.site n ⊢
      wp counter (.live k [] (f.after n)) [] Φ) :
    world γ f.before ∗ R ⊢ wp counter (.live (.exec (f.stmt i e) :: k) [] f.before) [] Φ := by
  have tail : world γ f.before ∗ True ∗ R ⊢
      wp counter (.live (.exec (f.stmt i e) :: k) [] f.before) [] Φ := by
    cpp_call (ctor γ f n i e fits type arg k []) with R
    intro exit out w
    iintro ⟨W,⟨%ok,X⟩,C⟩
    obtain ⟨rfl,rfl,rfl⟩ := ok
    simp only [resume,List.append_nil]
    iapply next $$ [$W $C $X]
  iintro ⟨W,C⟩
  iapply tail
  iframe

theorem construct_c (ctor : CtorSpec) (n : Int) (arg : ctorArg 0 = n) (fits : Fits n)
    (next : world γ (second n).before ∗ CounterRep γ first.site n ⊢
      wp counter (.live (start 1) [] (second n).before) [] Φ) :
    world γ first.before ⊢ wp counter (.live (start 0) [] first.before) [] Φ := by
  subst n
  have tail : world γ first.before ∗ True ⊢
      wp counter (.live (start 0) [] first.before) [] Φ := by
    refine construct_local (n := ctorArg 0) ctor first (ctorInfo statements[0]!) (ctorExpr statements[0]!)
      rfl Eval.lit fits (k := start 1) ?_
    have aligned : world γ (first.after (ctorArg 0)) ∗ CounterRep γ first.site (ctorArg 0) ⊢
        wp counter (.live (start 1) [] (first.after (ctorArg 0))) [] Φ := next
    iintro ⟨W,-,C⟩
    iapply aligned $$ [$W $C]
  iintro W
  iapply tail
  iframe

theorem construct_other (ctor : CtorSpec) (m : Int) (arg : ctorArg 1 = m) (fits : Fits m)
    (next : world γ ((second n).after m) ∗ CounterRep γ first.site n ∗ CounterRep γ (other n) m ⊢
      wp counter (.live (start 2) [] ((second n).after m)) [] Φ) :
    world γ (second n).before ∗ CounterRep γ first.site n ⊢
      wp counter (.live (start 1) [] (second n).before) [] Φ := by
  subst m
  exact construct_local (n := ctorArg 1) ctor (second n) (ctorInfo statements[1]!) (ctorExpr statements[1]!)
    rfl Eval.lit fits (k := start 2) next

theorem same_object {a : Site} {bs : StorageMap}
    (same : bs[a.root]? = a.bs[a.root]?) (room : a.bs.size ≤ bs.size) :
    CounterRep γ a n ⊢ CounterRep γ (extend a bs same room) n := by
  unfold CounterRep Site.Header
  simp only [extend,same]
  exact .rfl

theorem reserve_y
    (next : world γ (before n m) ∗ CounterRep γ (c n m) n ∗ CounterRep γ (other n) m ⊢
      wp counter (.live (.invoke callInfo advance [0] :: postCall n m)
        [.loc (c n m).view.loc] (before n m)) [] Φ) :
    world γ ((second n).after m) ∗ CounterRep γ first.site n ∗ CounterRep γ (other n) m ⊢
      wp counter (.live (start 2) [] ((second n).after m)) [] Φ := by
  have shift : world γ ((second n).after m) ⊢ world γ (before n m) := by
    apply world_transfer
    intro j b v h
    refine h.transport ?_ rfl
    have lt : j < ((second n).after m).blocks.size := h.bound
    change (((second n).after m).blocks.push (some temp))[j]? = _
    rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)]
  have left : CounterRep γ first.site n ⊢ CounterRep γ (c n m) n := same_object _ _
  apply To.wp (reserve n m)
  iintro ⟨W,C,O⟩
  ihave W := shift $$ W
  ihave C := left $$ C
  iapply next $$ [$W $C $O]

theorem finish_y
    (next : world γ (ready n m z) ∗ CounterRep γ (readSite n m z) m ∗
        CounterRep γ (c n m) z ∗ point γ (y n m) 0 z ⊢
      wp counter (.live (.eval sumExpr :: postRead) [] (ready n m z)) [] Φ) :
    world γ (advanced n m z) ∗ CounterRep γ (c n m) z ∗ CounterRep γ (other n) m ⊢
      wp counter (.live (postCall n m) [.num z] (advanced n m z)) [] Φ := by
  have gain : world γ (advanced n m z) ⊢ |==> (world γ (ready n m z) ∗ point γ (y n m) 0 z) := by
    unfold world point
    iintro ⟨%σ,%models,H⟩
    have no : Iris.Std.PartialMap.get? σ (y n m).block = none := by
      cases eq : Iris.Std.PartialMap.get? σ (y n m).block with
      | none => rfl
      | some value =>
        obtain ⟨g,v⟩ := value
        obtain ⟨b,live,_⟩ := models _ _ _ eq
        exact (y_not_live n m z live).elim
    have pres : Preserves (advanced n m z) (ready n m z) (y n m) := by
      intro j b v ne h
      refine h.transport ?_ rfl
      simp [post_y,ne]
    imod ghost_map_insert (y n m).block (0,z) no $$ H with ⟨H,X⟩
    imodintro
    isplitl [H]
    · iexists Iris.Std.insert σ (y n m).block (0,z)
      iframe
      ipureintro
      exact models.replace pres (y_ready n m z)
    · iframe
      ipureintro
      rfl
  have right : CounterRep γ (other n) m ⊢ CounterRep γ (readSite n m z) m := same_object _ _
  apply To.wp (init_y n m z)
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,C,O⟩
  ihave O := right $$ O
  imod gain $$ W with ⟨W,Y⟩
  imodintro
  iapply next $$ [$W $O $C $Y]

theorem both_orders (call : Method counter read (readSite n m z).view m m (.num m))
    (fits : Fits (z+m))
    (next : world γ (doneReading n m z) ∗ CounterRep γ (readSite n m z) m ∗ R ⊢
      wp counter (.live postRead [.num (z+m)] (doneReading n m z)) [] Φ) :
    world γ (ready n m z) ∗ CounterRep γ (readSite n m z) m ∗ R ⊢
      wp counter (.live (.eval sumExpr :: postRead) [] (ready n m z)) [] Φ := by
  have before : Eval counter operands.1 (ready n m z) (.num z) (ready n m z) :=
    Eval.load (Eval.var rfl) (y_ready n m z)
  have after : Eval counter operands.1 (doneReading n m z) (.num z) (doneReading n m z) :=
    Eval.load (Eval.var rfl) (y_done n m z)
  exact add_method (i := sumExpr.info) (j := operands.2.info) (k := postRead) (vs := [])
    (d := 0) (sc := scopes n m) call fits rfl rfl before after (get_arg n m z)
    (by intro; intro; rfl) rfl (read_room n m z) next

theorem release_member {site : Site} {mem out : Memory}
    (same : mem.blocks[site.root]? = site.bs[site.root]?)
    (runtime : out.constantFloor = none)
    (post : out.blocks = (mem.blocks.setIfInBounds site.root none).setIfInBounds site.value none)
    (dead : out.blocks[site.value]? = some none) :
    world γ mem ∗ CounterRep γ site n ⊢ |==> world γ out := by
  unfold CounterRep
  iintro ⟨W,%header,X⟩
  have pres : Preserves mem out (addr site.value) := by
    intro j b _ ne h
    have diff : site.root ≠ j := by
      intro eq
      subst j
      have ident : b = owner site.id site.value site.gen :=
        Option.some.inj (Option.some.inj (h.present.symm.trans (same.trans header)))
      have int := h.ty
      rw [ident] at int
      cases int
    refine h.transport ?_ runtime
    change site.value ≠ j at ne
    simp [post,ne,diff]
  iapply end_point (a := addr site.value) (g := site.gen) (n := n) dead pres $$ [$W $X]

theorem release_y (r : Int)
    (next : world γ (dropY n m z) ∗ R ⊢
      wp counter (.live (clean [(other n).view.loc,(c n m).view.loc]) [.num r] (dropY n m z)) [] Φ) :
    world γ (doneReading n m z) ∗ R ∗ point γ (y n m) 0 z ⊢
      wp counter (.live postRead [.num r] (doneReading n m z)) [] Φ := by
  have pres : Preserves (doneReading n m z) (dropY n m z) (y n m) := by
    intro j b _ ne h
    refine h.transport ?_ rfl
    simp [dropY,ne]
  have drop : world γ (doneReading n m z) ∗ point γ (y n m) 0 z ⊢ |==> world γ (dropY n m z) :=
    end_point (by guard_eq) pres
  apply To.wp (pop_y n m z r)
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,R,Y⟩
  imod drop $$ [$W $Y] with W
  imodintro
  iapply next $$ [$W $R]

theorem close_scope (r : Int)
    (ret : ⊢ Φ [] (.normal r)) :
    world γ (doneReading n m z) ∗ CounterRep γ (readSite n m z) m ∗
        CounterRep γ (c n m) z ∗ point γ (y n m) 0 z ⊢
      wp counter (.live postRead [.num r] (doneReading n m z)) [] Φ := by
  have first : world γ (dropY n m z) ∗ CounterRep γ (readSite n m z) m ⊢
      |==> world γ (dropOther n m z) := release_member (by guard_eq) (by guard_eq) (by guard_eq) (by guard_eq)
  have second : world γ (dropOther n m z) ∗ CounterRep γ (c n m) z ⊢
      |==> world γ (dropC n m z) := release_member (by guard_eq) (by guard_eq) (by guard_eq) (by guard_eq)
  have cleanup : world γ (dropY n m z) ∗ CounterRep γ (readSite n m z) m ∗ CounterRep γ (c n m) z ⊢
      wp counter (.live (clean [(other n).view.loc,(c n m).view.loc]) [.num r] (dropY n m z)) [] Φ := by
    apply To.wp (pop_other n m z r)
    refine BIBase.Entails.trans ?_ wp_update
    iintro ⟨W,O,C⟩
    imod first $$ [$W $O] with W
    imodintro
    have rest : world γ (dropOther n m z) ∗ CounterRep γ (c n m) z ⊢
        wp counter (.live (clean [(c n m).view.loc]) [.num r] (dropOther n m z)) [] Φ := by
      apply To.wp (pop_c n m z r)
      refine second.trans ((bupd_mono (To.wp (finish n m z r) (wp_end ?_))).trans wp_update)
      iintro -
      iapply ret
    iapply rest $$ [$W $C]
  have done := release_y r (R := iprop(CounterRep γ (readSite n m z) m ∗ CounterRep γ (c n m) z)) cleanup
  iintro ⟨W,O,C,Y⟩
  iapply done $$ [$W $O $C $Y]

/-- The exact two field observations at the return boundary of advance.
In particular the framed object has the same value as on entry. -/
theorem values_after_call (γ : GName) (n m z : Int) :
    world γ (advanced n m z) ∗ CounterRep γ (c n m) z ∗ CounterRep γ (other n) m ⊢
      ⌜(advanced n m z).load (.loc (addr (c n m).value)) = .ok (.num z) ∧
        (advanced n m z).load (.loc (addr (other n).value)) = .ok (.num m)⌝ := by
  iintro ⟨W,C,O⟩
  ihave %lhs := access (m := advanced n m z) (γ := γ) (c := c n m) (n := z) (by guard_eq) $$ [$W $C]
  ihave %rhs := access (m := advanced n m z) (γ := γ) (c := other n) (n := m) (by guard_eq) $$ [$W $O]
  ipureintro
  exact ⟨lhs.2.1,rhs.2.1⟩

end Theseus.Logic.Counter.Main

import Theseus.Library.Ring.Tag

/-! Construct and project the selected false tag, including its
zero-initialization and the registration and adoption of its base. -/
namespace Theseus.Library.Ring.Tag
open Logic IndexFrame

def derivedInfo := Source.info "838:33" (.record derivedName)
def baseInfo := Source.info "838:33" (.record tagName)
def baseInit : Expr := .construct baseInfo "" []
def build : Expr := .construct derivedInfo "zero" []
def temporary : Expr :=
  .cast {derivedInfo with cat := .xvalue} "MaterializeTemporaryExpr" build
def projection : Expr :=
  .baseCast {baseInfo with cat := .xvalue} [(tagName,false)] temporary
def expression : Expr := .construct baseInfo "" [projection]

def materialize (k : Code) : Code :=
  .cast {derivedInfo with cat := .xvalue} "MaterializeTemporaryExpr" :: k

variable {m : Memory} {p : Program} {k : Code} {vs : Stack}

private theorem constructZero {i : Info} {name : String} :
    To p (.live (.eval (.construct i name []) :: k) vs m)
      (.live (ctorCode i name [] ++ k) vs m) := by
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro t h
  cases h with
  | construct => exact .refl
  | ctorOrder _ _ perm =>
    obtain rfl := List.perm_nil.mp perm
    exact .refl

private theorem launchDerived (link : Header.Linked library p) (nz : m.blocks.size ≠ 0)
    (space : m.blocks.size+3 ≤ 2^31) :
    launchCtor p derivedInfo "" [] (materialize k) vs m.enter true =
      .live (.evalField (some (.loc (root m))) baseField baseInit ::
        .register "" (.loc (root m)) :: materialize k) vs (allocated m) := by
  have ty : derivedInfo.ty = .record derivedName := rfl
  have site : constructionSite (materialize k) = materialize k := rfl
  have zero : inheritedZero m.enter (materialize k) = .ok false := rfl
  have dest : recordDestination m.enter (materialize k) = .ok none := rfl
  simp only [launchCtor,show replacementSite (materialize k) = none by rfl,constructObject,
    ty,derived_def link,show directResult? (materialize k) = none by rfl,site,zero,dest,
    show arrayDestination (materialize k) = none by rfl,
    show baseDestination (materialize k) = none by rfl,derivedRecord,
    Bind.bind,Except.bind,Bool.true_or,reserve link nz space]
  rfl

def init (m : Memory) (k : Code) : Code :=
  .initField baseInfo (some (.loc (root m))) baseField :: k

private theorem launchBase (link : Header.Linked library p) (nz : m.blocks.size ≠ 0) :
    launchCtor p baseInfo "" [] (init m k) vs (allocated m) false =
      .live (.register "" (.loc (base m)) :: init m k) vs (started m) := by
  have zero : inheritedZero (allocated m) (init m k) = .ok true := by
    simp [inheritedZero,init,fieldOwner,Memory.preZeroed,baseField,root_at nz,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have dest : recordDestination (allocated m) (init m k) = .ok (some (base m)) := by
    simp [recordDestination,init,fieldOwner,baseField,Memory.member,Memory.recordAt,
      root_at nz,header,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  simp only [launchCtor,show replacementSite (init m k) = none by rfl,constructObject,
    show baseInfo.ty = .record tagName by rfl,base_def link,
    show directResult? (init m k) = none by rfl,show constructionSite (init m k) = init m k by rfl,
    zero,dest,show arrayDestination (init m k) = none by rfl,
    show baseDestination (init m k) = some (.loc (root m)) by rfl,baseRecord,
    Bind.bind,Except.bind,Bool.false_or,beginBase nz]
  rfl

def events (m : Memory) : Logic.Word := [.adopted ⟨base m,0,""⟩]

theorem materializeTag (link : Header.Linked library p) (nz : m.blocks.size ≠ 0)
    (space : m.blocks.size+3 ≤ 2^31) :
    EvalWord p temporary m.enter (.loc (root m)) (materialized m) (events m) := by
  intro k vs
  let owner := some (Value.loc (root m))
  let tail := Instr.register "" (.loc (root m)) :: materialize k
  refine Segment.lead (u := .live (.eval build :: materialize k) vs m.enter) rfl rfl ?_
  refine constructZero.trans ?_
  refine Segment.lead (u := .live (.evalField owner baseField baseInit :: tail) vs (allocated m))
    (congrArg (fun s => [s]) (launchDerived link nz space)) rfl ?_
  refine Segment.lead (u := .live (.eval baseInit :: init m tail) vs (allocated m)) rfl rfl ?_
  refine constructZero.trans ?_
  refine Segment.lead (u := .live (.register "" (.loc (base m)) :: init m tail) vs (started m))
    (congrArg (fun s => [s]) (launchBase link nz)) rfl ?_
  refine (To.register _ _).trans ?_
  rw [registerBase]
  refine Segment.emit (u := .live tail vs (nested m)) ?_ ?_ ?_
  · change [initializeField baseInfo owner baseField tail (.loc (base m) :: vs) (registered m)] = _
    simp [initializeField,pop,checked,owner,fieldOwner,adopt nz,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  · simp only [RollbackTrace.observe,init,baseField,nested,pair_base]
    rfl
  refine (To.register _ _).trans ?_
  rw [registerDerived]
  exact Segment.one rfl rfl

theorem project (nz : m.blocks.size ≠ 0) :
    (materialized m).baseCast [(tagName,false)] (.loc (root m)) =
      .ok (.loc (base m)) := by
  have re : (materialized m).element (root m) = .ok (header m .live) := root_element nz
  have be : (materialized m).element (base m) = .ok (child m .live true) := base_element
  have member : (materialized m).member (.loc (root m)) baseId = .ok (.loc (base m)) := by
    simp [Memory.member,Memory.recordAt,re,header,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  simp only [Memory.baseCast,List.foldlM_cons,List.foldlM_nil]
  change ((do
    let .loc a ← (materialized m).member (.loc (root m)) baseId
      | throw (.unsupported "missing base subobject")
    let _ ← (materialized m).element a
    return Value.loc a : Checked Value) >>= pure) = _
  rw [member]
  simp [be,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem projectTag (link : Header.Linked library p) (nz : m.blocks.size ≠ 0)
    (space : m.blocks.size+3 ≤ 2^31) :
    EvalWord p projection m.enter (.loc (base m)) (materialized m) (events m) := by
  intro k vs
  refine Segment.lead (u := .live (.eval temporary ::
    .baseCast {baseInfo with cat := .xvalue} [(tagName,false)] :: k) vs m.enter) rfl rfl ?_
  refine (materializeTag link nz space _ _).follow (Segment.one ?_ rfl)
  change [convertBase p {baseInfo with cat := .xvalue} [(tagName,false)] k
    (.loc (root m) :: vs) (materialized m)] = _
  rw [convertBase,project nz]
  rfl

private theorem launchCopy (link : Header.Linked library p) (space : m.blocks.size+3 ≤ 2^31)
    (site : ArgumentSite k) :
    launchCtor p baseInfo "" [0] k (.loc (base m) :: vs) (materialized m) false =
      .live (.register "" (.loc (copy m)) :: k) vs (pending m) := by
  simp only [launchCtor,show replacementSite k = none by cases site <;> rfl,constructObject,
    show baseInfo.ty = .record tagName by rfl,base_def link,
    show directResult? k = none by cases site <;> rfl,
    show constructionSite k = k by cases site <;> rfl,
    show inheritedZero (materialized m) k = .ok false by cases site <;> rfl,
    show recordDestination (materialized m) k = .ok none by cases site <;> rfl,
    show arrayDestination k = none by cases site <;> rfl,
    show baseDestination k = none by cases site <;> rfl,baseRecord,
    Bind.bind,Except.bind,Bool.false_or,beginCopy space]
  rfl

theorem construct (link : Header.Linked library p) (nz : m.blocks.size ≠ 0)
    (space : m.blocks.size+3 ≤ 2^31) (site : ArgumentSite k) :
    Segment p (.live (.eval expression :: k) vs m.enter)
      (.live k (.loc (copy m) :: vs) (ready m)) (events m) := by
  refine (EvalWord.constructOne (projectTag link nz space) (launchCopy link space site)).follow ?_
  refine (To.register _ _).trans ?_
  rw [registerCopy]
  exact .refl

end Theseus.Library.Ring.Tag

import Theseus.Library.IntList.Accounting

/-! Client-side composition over actual call expressions. Each response
is retained on the machine stack. Every pop additionally reads back the
output, including a failed pop. The caller may retain arbitrary frames. -/
noncomputable section
namespace Theseus.Library.IntList.Trace
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def observe (xs : List Int) (old : Int) (a : Action) (vs : Stack) : Stack :=
  match a with
  | .empty => boolean xs.isEmpty :: vs
  | .pop .. => .num (xs.headD old) :: boolean (!xs.isEmpty) :: vs
  | _ => .unit :: vs

def current (xs : List Int) (old : Int) : Action → Int
  | .pop .. => xs.headD old
  | _ => old

def replay (xs : List Int) (old : Int) (vs : Stack) : List Action → Int × Stack
  | [] => (old,vs)
  | a :: rest => replay (a.update xs) (current xs old a) (observe xs old a vs) rest

def allowed (d : Addr) (g : Nat) (old : Int) : Action → Prop
  | .push x => Fits x
  | .pop a h y => a = d ∧ h = g ∧ y = old
  | _ => True

def Legal (d : Addr) (g : Nat) (xs : List Int) (old : Int) : List Action → Prop
  | [] => True
  | a :: rest => allowed d g old a ∧ Legal d g (a.update xs) (current xs old a) rest

structure Inputs (p : Program) (V : View) (s : Site) (d : Addr) (sc : List Scope) where
  self : Expr
  ref : Expr
  arg : Int → Expr
  info : Action → Info
  read : Info
  receiver : ∀ {m xs}, V.live m s xs → m.scopes = sc → Eval p self m (.ptr s.loc) m
  output : ∀ {m xs}, V.live m s xs → m.scopes = sc → Eval p ref m (.loc d) m
  input : ∀ {m xs x}, V.live m s xs → m.scopes = sc → Fits x → Eval p (arg x) m (.num x) m

variable {p : Program} {V : View} {s : Site} {d : Addr} {sc : List Scope}
  {m : Memory} {γ : GName} {k : Code} {vs : Stack} {w : Word} {Φ : Post}
  {R : Assertion} {xs : List Node} {old : Int} {g : Nat} {a : Action} {actions : List Action}

def Inputs.call (src : Inputs p V s d sc) (a : Action) : Expr :=
  .call (src.info a) a.name (src.self :: match a with
    | .push x => [src.arg x]
    | .pop .. => [src.ref]
    | _ => [])

def Inputs.code (src : Inputs p V s d sc) (a : Action) : Code :=
  .eval (src.call a) :: match a with
    | .pop .. => [.eval (.cast src.read "LValueToRValue" src.ref)]
    | _ => []

theorem ordinary (src : Inputs p V s d sc) (ok : Object.Ordinary k) (actions : List Action) :
    Object.Ordinary (actions.flatMap src.code ++ k) := by
  induction actions with
  | nil => exact ok
  | cons a _ ih =>
    rw [List.flatMap_cons,List.append_assoc]
    cases a <;> exact ih

theorem valid (away : ¬footprint s xs d.block) (legal : allowed d g old a) : a.valid s xs := by
  cases a with
  | push => exact legal
  | pop a h y =>
    obtain ⟨rfl,_,_⟩ := legal
    exact away
  | empty | reverse | clear => trivial

private theorem apply_call (spec : Spec p V) (src : Inputs p V s d sc) (ok : Object.Ordinary k)
    (live : V.live m s xs) (scope : m.scopes = sc) (away : ¬footprint s xs d.block)
    (legal : allowed d g old a) (room : m.blocks.size + a.cost xs ≤ 2^31) :
    Rule γ p (.live (.eval (src.call a) :: k) vs m) m iprop(V.own γ s xs ∗ a.input γ) k vs
      (post V γ m s xs a) := by
  have step := spec.invoke a γ m s xs k vs ok live (valid away legal) room
  have self := src.receiver live scope
  cases a with
  | empty | reverse | clear => exact step.nullary self
  | push x => exact step.unary self (src.input live scope legal)
  | pop a h y =>
    obtain ⟨rfl,_,_⟩ := legal
    exact step.unary self (src.output live scope)

private theorem isEmpty (xs : List Node) : (values xs).isEmpty = xs.isEmpty := by
  simp [values]

private theorem invoke (spec : Spec p V) (src : Inputs p V s d sc) (ok : Object.Ordinary k)
    (live : V.live m s xs) (scope : m.scopes = sc) (away : ¬footprint s xs d.block)
    (legal : allowed d g old a) (room : m.blocks.size + a.cost xs ≤ 2^31)
    (next : ∀ mid, V.live mid s (a.next m xs) → Effect m mid s xs a →
      iprop(heap γ mid ∗ V.own γ s (a.next m xs) ∗ integer γ d g (current (values xs) old a) ∗ R ⊢
        wp p (.live k (observe (values xs) old a vs) mid) w Φ)) :
    heap γ m ∗ V.own γ s xs ∗ integer γ d g old ∗ R ⊢
      wp p (.live (src.code a ++ k) vs m) w Φ := by
  cases a with
  | pop a h y =>
    obtain ⟨rfl,rfl,rfl⟩ := legal
    let tail := Instr.eval (.cast src.read "LValueToRValue" src.ref) :: k
    have step := apply_call (a := .pop a h y) (g := h) (old := y) (γ := γ) (vs := vs) (k := tail)
      spec src ok live scope away ⟨rfl,rfl,rfl⟩ room
    refine BIBase.Entails.trans ?_ ((step.frame R).use (hist := w) (post := Φ) (fun e mid word => by
      dsimp only [post,Action.output]
      iintro ⟨W,⟨⟨%facts,H,X⟩,F⟩⟩
      obtain ⟨rfl,rfl,l,effect⟩ := facts
      ihave %cell := Indexed.agreement $$ [$W $X]
      obtain ⟨b,slot⟩ := cell
      have read := eval_read (i := src.read) (src.output l (effect.scopes.trans scope))
        slot (by intro eq; cases eq)
      have cont := next mid l effect
      simp only [observe,current,isEmpty] at cont
      simp only [List.append_nil,resume,Action.result,tail]
      iapply (read _ _).wp cont $$ [$W $H $X $F]))
    iintro ⟨W,H,X,F⟩
    dsimp only [Action.input]
    iframe
  | empty | push _ | clear | reverse =>
    have step := apply_call (γ := γ) (vs := vs) spec src ok live scope away legal room
    refine BIBase.Entails.trans ?_ ((step.frame iprop(integer γ d g old ∗ R)).use (hist := w) (post := Φ) (fun e mid word => by
      dsimp only [post]
      iintro ⟨W,⟨⟨%facts,H,-⟩,X,F⟩⟩
      obtain ⟨rfl,rfl,l,effect⟩ := facts
      have cont := next mid l effect
      simp only [observe,current,isEmpty] at cont
      simp only [List.append_nil,resume,Action.result]
      iapply cont $$ [$W $H $X $F]))
    iintro ⟨W,H,F⟩
    dsimp only [Action.input]
    iframe

private theorem budget :
    History.budget (values xs) (a :: actions) =
      a.cost xs + History.budget (a.update (values xs)) actions := by
  cases a <;> simp [History.budget,values,Action.cost]

/-- This produces a History from linked invocation rules, rather than
assuming an execution of the abstract state machine. -/
theorem run (spec : Spec p V) (src : Inputs p V s d sc) (ok : Object.Ordinary k)
    (live : V.live m s xs) (scope : m.scopes = sc) (away : ¬footprint s xs d.block)
    (legal : Legal d g (values xs) old actions)
    (room : m.blocks.size + History.budget (values xs) actions ≤ 2^31)
    (next : ∀ out ys, V.live out s ys → History V s m xs actions out ys →
      let result := replay (values xs) old vs actions
      iprop(heap γ out ∗ V.own γ s ys ∗ integer γ d g result.1 ∗ R ⊢
        wp p (.live k result.2 out) w Φ)) :
    heap γ m ∗ V.own γ s xs ∗ integer γ d g old ∗ R ⊢
      wp p (.live (actions.flatMap src.code ++ k) vs m) w Φ := by
  induction actions generalizing m xs old vs with
  | nil => exact next m xs live (.nil live)
  | cons a rest ih =>
    rw [List.flatMap_cons,List.append_assoc]
    rw [Legal] at legal
    rw [budget] at room
    have bound : m.blocks.size + a.cost xs ≤ 2^31 := by omega
    iintro ⟨W,H,X,F⟩
    ihave %cell := Indexed.agreement $$ [$W $X]
    obtain ⟨b,slot⟩ := cell
    have oldSlot := (Array.getElem?_eq_some_iff.mp slot.present).choose
    iapply invoke (R := R) spec src (ordinary src ok rest) live scope away legal.1 bound
      (fun mid active effect => by
        have safe : ¬footprint s (a.next m xs) d.block := by
          rintro (site|node)
          · exact away (.inl site)
          · exact (Action.source node).elim (fun prev => away (.inr prev)) (Nat.not_le_of_lt oldSlot)
        refine ih active (effect.scopes.trans scope) safe ?_ ?_ ?_
        · rw [Action.refinement]
          exact legal.2
        · rw [effect.size,Action.refinement]
          omega
        · intro out ys after tail
          have cont := next out ys after (.step live (valid away legal.1) bound effect tail)
          simpa only [replay,Action.refinement] using cont) $$ [$W $H $X $F]

end Theseus.Library.IntList.Trace

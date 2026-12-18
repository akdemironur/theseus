import Theseus.CoreCheck

/-! A declaration and gap judgment on the original core syntax.
A gap names the selected declaration or alias and the replacement
type. The indices describe the syntactic obligation on fallthrough.
Actual control transfers and exceptions are checked by the instruction
rules separately. -/

namespace Theseus.CoreLife

def Fresh (e : Env) (x : Param) : Prop :=
  x.id.isEmpty = false ∧ ∀ y ∈ e, y.id ≠ x.id

def ReceiverField (p : Program) (e : Env) (f : Param) : Prop :=
  ∃ x ∈ e, x.id = "this" ∧ ∃ t r, x.ty = .ptr t ∧ recordOf p t = some r ∧ f ∈ r.fields

inductive HandlerEnv (e : Env) : Option Param → Env → Prop where
  | catchAll : HandlerEnv e none e
  | integer : v.ty = .int → Fresh e v → HandlerEnv e (some v) (v :: e)

/-- Ordinary evaluation is unavailable in a gap. A direct throw
or local scalar reset preserves the gap, as does a placement with a throwing argument.
A potentially returning placement must select the same binding and
type. Its exceptional continuation remains subject to the handler rule. -/
inductive EffectRule (p : Program) (e : Env) : Gap → Expr → Gap → Prop where
  | plain : exprOK p e a = true → EffectRule p e none a none
  | reset : resetLocal e a = true → exprOK p e a = true → EffectRule p e g a g
  | raise : exprOK p e (.raise i v) = true → EffectRule p e g (.raise i v) g
  | destroy : declared e x (.record n) = true →
      EffectRule p e none (.endClass i x n) (some (x,n))
  | place : declared e x (.record n) = true → j.ty = .record n →
      (∀ a ∈ args, gapArg a = true) → exprOK p e (.construct j ctor args) = true →
      (∀ a ∈ args, noReturnArg a = false) →
      EffectRule p e (some (x,n)) (.placeClass i x n (.construct j ctor args)) none
  | interrupted : declared e x (.record n) = true → j.ty = .record n →
      (∀ a ∈ args, gapArg a = true) → exprOK p e (.construct j ctor args) = true →
      (∃ a ∈ args, noReturnArg a = true) →
      EffectRule p e (some (x,n)) (.placeClass i x n (.construct j ctor args)) (some (x,n))

mutual

/-- The enclosing statement passes on only the gap obligation.
A block and a sequence each check their own list with its local names. -/
inductive StmtRule (p : Program) : Env → Gap → Stmt → Gap → Prop where
  | skip : StmtRule p e g .skip g
  | seq : SequenceRule p e g xs h → StmtRule p e g (.seq xs) h
  | block : SequenceRule p e g xs h → StmtRule p e g (.block xs) h
  | eval : EffectRule p e g a h → StmtRule p e g (.eval a) h
  | cleanup : EffectRule p e g a h → StmtRule p e g (.eval (.cleanup i a)) h
  | field : f.ty = a.info.ty → exprOK p e a = true → ReceiverField p e f →
      StmtRule p e none (.fieldInit f a) none
  | branch : exprOK p e test = true → StmtRule p e none y h → StmtRule p e none n h →
      StmtRule p e none (.branch test y n) h
  | attempt : HandlerEnv e x e' → StmtRule p e g body a → StmtRule p e' g handler b →
      (a = b ∨ throwsDirect body = true) →
      StmtRule p e g (.attempt body [(x,handler)]) b
  | ret : exprOK p e a = true → StmtRule p e none (.ret (some a)) none

/-- The frontend can wrap a single declaration in a sequence.
Both spellings make a fresh name available in the remaining list. -/
inductive SequenceRule (p : Program) : Env → Gap → List Stmt → Gap → Prop where
  | nil : SequenceRule p e g [] g
  | decl : Fresh e x → x.ty = a.info.ty → exprOK p e a = true →
      SequenceRule p (x :: e) none ss h → SequenceRule p e none (.decl x a :: ss) h
  | wrapped : Fresh e x → x.ty = a.info.ty → exprOK p e a = true →
      SequenceRule p (x :: e) none ss h → SequenceRule p e none (.seq [.decl x a] :: ss) h
  | cons : (∀ x a, s ≠ .seq [.decl x a]) → StmtRule p e g s h → SequenceRule p e h ss k →
      SequenceRule p e g (s :: ss) k

end

structure Declarative (p : Program) : Prop extends Fragment p where
  derivation : ∀ f ∈ p.funcs, StmtRule p f.params none f.body none

private theorem ty_eq {x y : Ty} (h : (x == y) = true) : x = y := by
  induction x generalizing y <;> cases y <;> (try first | rfl | contradiction)
  case ptr.ptr _ ih _ => exact congrArg Ty.ptr (ih h)
  case array.array a n ih b m =>
    change (a == b && n == m) = true at h
    obtain ⟨eq,len⟩ := Bool.and_eq_true_iff.mp h
    rw [ih eq,beq_iff_eq.mp len]
  case record.record a b =>
    change (a == b) = true at h
    rw [beq_iff_eq.mp h]

private theorem guard_ok {q : Prop} [Decidable q] {a : Unit} :
    (guard q : Option Unit) = some a ↔ q := by
  cases a
  by_cases h : q <;> simp [guard, h] <;> intro eq <;> cases eq

private theorem fresh_extend {e e' : Env} {x : Param} (h : extend e x = some e') :
    Fresh e x ∧ e' = x :: e := by
  simp [extend, Fresh, Option.bind_eq_some_iff, guard_ok] at h ⊢
  exact ⟨h.1,h.2.symm⟩

private theorem ordinary_effect {p : Program} {e : Env} {a : Expr} {g : Gap}
    (whenGap : (g = none ∨ throwsDirect (.eval a) = true) ∨ resetLocal e a = true) (typed : exprOK p e a = true) :
    EffectRule p e g a g := by
  rcases whenGap with (rfl | raise) | reset
  · exact .plain typed
  · cases a <;> first | contradiction | exact .raise typed
  · exact .reset reset typed

private theorem effects {p : Program} {e : Env} {g h : Gap} {a : Expr}
    (ok : effect p e g a = some h) : StmtRule p e g (.eval a) h := by
  let stripped := match a with | .cleanup _ x => x | x => x
  have wrap : EffectRule p e g stripped h → StmtRule p e g (.eval a) h := by
    unfold stripped
    split
    · exact StmtRule.cleanup
    · exact StmtRule.eval
  apply wrap
  unfold effect at ok
  dsimp only at ok
  split at ok
  · rename_i heq
    rw [show stripped = _ from heq]
    simp [Option.bind_eq_some_iff, guard_ok] at ok
    obtain ⟨⟨rfl,decl⟩,rfl⟩ := ok
    exact .destroy decl
  · rename_i heq
    rw [show stripped = _ from heq]
    simp only [Bind.bind, Option.bind_eq_some_iff, guard_ok, exists_const] at ok
    obtain ⟨check,ok⟩ := ok
    obtain ⟨eq,decl⟩ := Bool.and_eq_true_iff.mp check
    cases beq_iff_eq.mp eq
    split at ok <;> try contradiction
    simp [Option.bind_eq_some_iff, guard_ok] at ok
    obtain ⟨⟨⟨ty,args⟩,typed⟩,eq⟩ := ok
    subst h
    split
    · exact .interrupted decl (ty_eq ty) args typed (by assumption)
    · rename_i returns
      exact .place decl (ty_eq ty) args typed fun a ha =>
        Bool.eq_false_iff.mpr fun hn => returns ⟨a,ha,hn⟩
  · simp [Option.bind_eq_some_iff, guard_ok] at ok
    obtain ⟨⟨whenGap,typed⟩,rfl⟩ := ok
    exact ordinary_effect whenGap typed

private theorem judgment (p : Program) :
    (∀ e g s h, flow p e g s = some h → StmtRule p e g s h) ∧
    (∀ e g xs h, sequenceFlow p e g xs = some h → SequenceRule p e g xs h) := by
  apply flow.mutual_induct_unfolding p
    (fun e g s res => ∀ h, res = some h → StmtRule p e g s h)
    (fun e g xs res => ∀ h, res = some h → SequenceRule p e g xs h)
  · intro e g h eq
    cases eq
    exact .skip
  · intro e g xs ih h ok
    exact .seq (ih _ ok)
  · intro e g xs ih h ok
    exact .block (ih _ ok)
  · intro e g a h ok
    exact effects ok
  · intro e g f a h ok
    simp [Option.bind_eq_some_iff, guard_ok] at ok
    obtain ⟨⟨⟨⟨rfl,ty⟩,typed⟩,x,hx,field⟩,rfl⟩ := ok
    apply StmtRule.field (ty_eq ty) typed
    split at field <;> try contradiction
    rename_i t ht
    simp [Option.any_eq_true] at field
    obtain ⟨id,r,hr,hf⟩ := field
    exact ⟨x,hx,id,t,r,ht,hr,hf⟩
  · intro e g test y n iy ino h ok
    simp [Option.bind_eq_some_iff, guard_ok] at ok
    obtain ⟨⟨rfl,typed⟩,a,hy,b,hn,rfl,rfl⟩ := ok
    exact .branch typed (iy _ hy) (ino _ hn)
  · intro e g body handler jp ib ih h ok
    simp [jp, Option.bind_eq_some_iff, guard_ok] at ok
    obtain ⟨a,bodyOK,handlerOK,join⟩ := ok
    exact .attempt .catchAll (ib _ bodyOK) (ih _ _ handlerOK) join
  · intro e g body handler jp v ib ih h ok
    simp [jp, Option.bind_eq_some_iff, guard_ok] at ok
    obtain ⟨ty,e',ext,a,bodyOK,handlerOK,join⟩ := ok
    obtain ⟨fresh,rfl⟩ := fresh_extend ext
    exact .attempt (.integer (ty_eq ty) fresh) (ib _ bodyOK) (ih _ _ handlerOK) join
  · intro e g a h ok
    simp [Option.bind_eq_some_iff, guard_ok] at ok
    obtain ⟨⟨rfl,typed⟩,rfl⟩ := ok
    exact .ret typed
  · intros
    contradiction
  · intro e g h ok
    cases ok
    exact .nil
  · intro e g ss x a ih h ok
    simp [Option.bind_eq_some_iff, guard_ok] at ok
    obtain ⟨⟨⟨rfl,ty⟩,typed⟩,e',ext,rest⟩ := ok
    obtain ⟨fresh,rfl⟩ := fresh_extend ext
    exact .decl fresh (ty_eq ty) typed (ih _ _ rest)
  · intro e g ss x a ih h ok
    simp [Option.bind_eq_some_iff, guard_ok] at ok
    obtain ⟨⟨⟨rfl,ty⟩,typed⟩,e',ext,rest⟩ := ok
    obtain ⟨fresh,rfl⟩ := fresh_extend ext
    exact .wrapped fresh (ty_eq ty) typed (ih _ _ rest)
  · intro e g s ss _ nw ih it h ok
    obtain ⟨mid,hd,tl⟩ := Option.bind_eq_some_iff.mp ok
    exact .cons nw (ih _ hd) (it _ _ tl)

theorem flow_declarative (h : flow p e g s = some k) : StmtRule p e g s k :=
  (judgment p).1 _ _ _ _ h

theorem sequenceFlow_declarative (h : sequenceFlow p e g xs = some k) : SequenceRule p e g xs k :=
  (judgment p).2 _ _ _ _ h

theorem screen_declarative {p : Program} (h : screen p = true) : Declarative p := by
  have fragment := screen_sound h
  refine ⟨fragment, ?_⟩
  intro f mem
  have chk := fragment.bodies _ mem
  exact flow_declarative (beq_iff_eq.mp (Bool.and_eq_true_iff.mp chk).2)

theorem Accepted.declarative {p : Program} (h : Accepted p) : Declarative p :=
  screen_declarative h.grammar

end Theseus.CoreLife

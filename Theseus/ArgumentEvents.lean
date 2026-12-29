import Theseus.Logic.Int

/-! N4861 [expr.call]/8. Initialization of each by-value parameter,
including its loads and side effects, finishes before the next begins.
The source relation chooses an outstanding occurrence and consumes it.
The machine observation reads actual stack, instruction and memory states.
The two meet at the invoke boundary, before entering the callee. -/
namespace Theseus.ArgumentEvents
open Logic

abbrev Occurrence := Expr × Nat

/-- The C++ choice rule has no scheduler, list permutation or fuel parameter. -/
inductive Select : List Occurrence → List Occurrence → Prop where
  | done : Select [] []
  | take : Select (left ++ right) rest →
      Select (left ++ x :: right) (x :: rest)

theorem select_iff {xs ys : List Occurrence} : Select xs ys ↔ ys.Perm xs := by
  constructor
  · intro h
    induction h with
    | done => exact .refl _
    | take _ ih => exact (ih.cons _).trans List.perm_middle.symm
  · intro h
    induction ys generalizing xs with
    | nil => rw [List.nil_perm.mp h]; exact .done
    | cons x rest ih =>
      obtain ⟨left,right,rfl⟩ := List.mem_iff_append.mp (h.mem_iff.mp List.mem_cons_self)
      exact .take (ih (h.trans List.perm_middle).cons_inv)

/-- Capture records the value handed to the parameter. It marks the end of
    the initialization group, not an extra memory operation. -/
inductive Event where
  | load (a : Addr) (value : Int)
  | store (a : Addr) (value : Int)
  | capture (value : Int)
  deriving DecidableEq, Repr

/-- Address and int-object premises are independent of the Step rules.
    Addresses may alias between parameters. -/
inductive Init : Memory → Expr → List Event → Value → Memory → Prop where
  | literal : i.ty = .int → Fits n →
      Init m (.lit i n) [.capture n] (.num n) m
  | read : {id : String} → m.lookup id = .ok (.loc a) → HasInt m a b n → Fits n →
      Init m (.cast i "LValueToRValue" (.var j id))
        [.load a n, .capture n] (.num n) m
  | post : {id : String} → m.lookup id = .ok (.loc a) → HasInt m a b n → Fits n → i.ty = .int →
      Fits (n+1) →
      Init m (.unary i "++" true (.var j id))
        [.load a n, .store a (n+1), .capture n] (.num n) (putInt m a b (n+1))
  | pre : {id : String} → m.lookup id = .ok (.loc a) → HasInt m a b n → Fits n → i.ty = .int →
      Fits (n+1) →
      Init m (.cast l "LValueToRValue" (.unary i "++" false (.var j id)))
        [.load a n, .store a (n+1), .load a (n+1), .capture (n+1)]
        (.num (n+1)) (putInt m a b (n+1))

/-- Source execution, in the chosen order. The next group starts from
    the memory left by its predecessor. Results are in evaluation order. -/
inductive Groups : Memory → List Occurrence → List Event → Stack → Memory → Prop where
  | done : Groups m [] [] [] m
  | next : Init m e head v mid → Groups mid tail rest vs out →
      Groups m ((e,j) :: tail) (head ++ rest) (v :: vs) out

/-- No faults, throws, or missing object premises in *any* source order.
    Only needed for the machine-to-source direction. -/
def Defined (args : List Expr) (m : Memory) :=
  ∀ xs, Select args.zipIdx xs → ∃ es vals out, Groups m xs es vals out

/-- Recover occurrence identity even for repetitions of the very same AST. -/
def tag : List Nat → List Event → List (Nat × Event)
  | j :: js, e :: es => (j,e) :: tag (match e with | .capture _ => js | _ => j :: js) es
  | _, _ => []

/-- Observe the two sides of a transition. In particular a write is
    observed by reading back the *new* memory, not by predicting n+1. -/
def observe : State → State → List Event
  | .live (.eval (.lit ..) :: _) _ _, .live _ (.num n :: _) _ => [.capture n]
  | .live (.cast _ "LValueToRValue" :: _) (.loc a :: _) _, .live _ (.num n :: _) _ =>
    [.load a n, .capture n]
  | .live (.unary _ "++" post :: _) (.loc a :: _) m, .live _ (v :: _) out =>
    match m.load (.loc a), out.load (.loc a) with
    | .ok (.num n), .ok (.num z) =>
      [.load a n, .store a z] ++ (match post,v with | true,.num r => [.capture r] | _,_ => [])
    | _,_ => []
  | _,_ => []

/-- Every unrestricted path admits this instrumentation, including
    alternatives the source rules might have forgotten. -/
inductive Path (p : Program) : Nat → State → List Event → State → Prop where
  | refl : Path p 0 s [] s
  | cons : Step p .all s t → Path p n t es u → Path p (n+1) s (observe s t ++ es) u

/-- After scheduling, these scalar operations have exactly one successor. -/
private inductive Forced (p : Program) : Nat → State → List Event → State → Prop where
  | refl : Forced p 0 s [] s
  | cons : CoreLife.outgoing p s = [t] → observe s t = head → Forced p n t tail u →
      Forced p (n+1) s (head ++ tail) u

variable {p : Program} {s t u : State} {es log : List Event} {d n : Nat}
  {m out : Memory} {i j : Info} {id f : String} {b : Block} {a : Addr} {x : Int}
  {k : Code} {vs vals : Stack} {e : Expr} {xs : List Occurrence}

theorem steps_iff : Steps p .all n s t ↔ ∃ events, Path p n s events t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨_,.refl⟩
    | cons edge _ ih => obtain ⟨_,tail⟩ := ih; exact ⟨_,.cons edge tail⟩
  · rintro ⟨_,h⟩
    induction h with
    | refl => exact .refl
    | cons edge _ ih => exact .cons edge ih

private theorem Forced.exact (h : Forced p n s es t) :
    Path p n s log u ↔ log = es ∧ u = t := by
  induction h generalizing log with
  | refl => constructor; · intro path; cases path; exact ⟨rfl,rfl⟩
            · rintro ⟨rfl,rfl⟩; exact .refl
  | cons one obs _ ih =>
    constructor
    · intro path
      cases path with
      | cons first rest =>
        have mem := CoreLife.mem_outgoing.mpr first
        rw [one,List.mem_singleton] at mem
        subst_vars
        obtain ⟨rfl,rfl⟩ := ih.mp rest
        exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      rw [← obs]
      exact .cons (CoreLife.mem_outgoing.mp (by rw [one]; exact List.mem_cons_self))
        (ih.mpr ⟨rfl,rfl⟩)

private theorem Forced.trans (h : Forced p d s es t) (tail : Forced p n t log u) :
    Forced p (d+n) s (es ++ log) u := by
  induction h with
  | refl => simpa using tail
  | cons one obs _ ih =>
    rw [Nat.succ_add, List.append_assoc]
    exact .cons one obs (ih tail)

/-- Counts only determine the boundary. No search cutoff is assumed. -/
def ticks : Expr → Nat
  | .lit .. => 1
  | .cast _ _ (.unary ..) => 5
  | _ => 3

private theorem lookupStep (get : m.lookup id = .ok (.loc a)) :
    CoreLife.outgoing p (.live (.eval (.var j id) :: k) vs m) =
      [.live k (.loc a :: vs) m] := by
  change [readVar j id k vs m] = _
  simp [readVar, get, Bind.bind, Except.bind, checked]
  rfl

private theorem loadStep (live : HasInt m a b x) :
    CoreLife.outgoing p (.live (.cast i "LValueToRValue" :: k) (.loc a :: vs) m) =
      [.live k (.num x :: vs) m] := by
  change [applyCast i "LValueToRValue" k (.loc a :: vs) m] = _
  simp [applyCast, pop, castValue, live.load, Bind.bind, Except.bind, checked]
  rfl

private theorem incStep {post : Bool} (live : HasInt m a b x) (ty : i.ty = .int)
    (fits : Fits (x+1)) :
    CoreLife.outgoing p (.live (.unary i "++" post :: k) (.loc a :: vs) m) =
      [.live k ((if post then .num x else .loc a) :: vs) (putInt m a b (x+1))] := by
  change [applyUnary i "++" post k (.loc a :: vs) m] = _
  have add : binaryValue m .int "+" (.num x) (.num 1) = .ok (.num (x+1)) :=
    arithmetic_int fits
  simp [applyUnary, pop, unaryOp, ty, checked, Bind.bind, Except.bind, live.modifiable, live.load,
    Pure.pure, Except.pure, add, live.write]

private theorem Init.forced {v : Value} (h : Init m e es v out) :
    Forced p (ticks e) (.live (.eval e :: k) vs m) es (.live k (v :: vs) out) := by
  cases h with
  | literal ty fit =>
    rename_i num info
    have value : Theseus.literal info num = .num num := by
      have good := arithmetic_int fit
      unfold arithmetic at good
      simp only [Theseus.literal,ty]
      split at good
      · contradiction
      · exact Except.ok.inj good
    refine Forced.cons (head := [.capture num]) (tail := []) ?_ rfl .refl
    change [State.live k (Theseus.literal info num :: vs) m] = _
    rw [value]
  | read get live _ =>
    exact .cons (head := []) rfl rfl (.cons (head := []) (lookupStep get) rfl
      (.cons (head := [_,_]) (tail := []) (loadStep live) rfl .refl))
  | post get live _ ty fit =>
    refine .cons (head := []) rfl rfl (.cons (head := []) (lookupStep get) rfl
      (.cons (head := [_,_,_]) (tail := []) (incStep live ty fit) ?_ .refl))
    simp [observe,live.load,(live.put _).load]
  | pre get live _ ty fit =>
    refine .cons (head := []) rfl rfl (.cons (head := []) rfl rfl
      (.cons (head := []) (lookupStep get) rfl
        (.cons (head := [_,_]) (incStep live ty fit) ?_
          (.cons (head := [_,_]) (tail := []) (loadStep (live.put _)) rfl .refl))))
    simp [observe,live.load,(live.put _).load]

private def cost (xs : List Occurrence) := ((xs.map Prod.fst).map ticks).sum

private theorem cost_perm {ys : List Occurrence} (perm : xs.Perm ys) : cost xs = cost ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [cost,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [cost,List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem Groups.length (h : Groups m xs es vals out) : vals.length = xs.length := by
  induction h <;> simp_all

private theorem Groups.forced (h : Groups m xs es vals out) :
    Forced p (cost xs) (.live (xs.map (fun a => .eval a.1) ++ k) vs m) es
      (.live k (vals.reverse ++ vs) out) := by
  induction h generalizing vs with
  | done => exact .refl
  | next first _ ih =>
    simp only [cost,List.map_cons,List.sum_cons,List.cons_append,List.reverse_cons,
      List.append_assoc]
    exact first.forced.trans ih

/-- Count from evaluating the call up to, but excluding, invoke. -/
def boundary (args : List Expr) : Nat := (args.map ticks).sum + 1

def entry (i : Info) (f : String) (args : List Expr) (k : Code) (vs : Stack) (m : Memory) :=
  State.live (.eval (.call i f args) :: k) vs m

def atInvoke (i : Info) (f : String) (k : Code) (vs : Stack)
    (xs : List Occurrence) (vals : Stack) (out : Memory) :=
  State.live (.invoke i f (xs.map Prod.snd) :: k) (vals.reverse ++ vs) out

variable {args : List Expr}

private theorem scheduled (sel : Select args.zipIdx xs) (groups : Groups m xs es vals out) :
    Path p (args.map ticks).sum (.live (callCode i f xs ++ k) vs m) log t ↔
      log = es ∧ t = atInvoke i f k vs xs vals out := by
  have eq := cost_perm (select_iff.mp sel)
  have costEq : cost xs = (args.map ticks).sum := by
    rw [eq]; simp only [cost,List.zipIdx_map_fst]
  rw [← costEq]
  simp only [callCode,List.append_assoc,List.singleton_append,atInvoke]
  exact groups.forced.exact

/-- Every complete legal trace is realized, even if a different order faults. -/
theorem realize (free : isMethod p f = false) (sel : Select args.zipIdx xs)
    (groups : Groups m xs es vals out) :
    Path p (boundary args) (entry i f args k vs m) es (atInvoke i f k vs xs vals out) := by
  have first : Step p .all (entry i f args k vs m) (.live (callCode i f xs ++ k) vs m) :=
    .callOrder rfl ⟨select_iff.mp sel,by simp [free]⟩
  exact Path.cons first ((scheduled sel groups).mpr ⟨rfl,rfl⟩)

/-- No filtering of machine endpoints. Every unrestricted path of this
    length has precisely the source effects, stack and final memory. -/
theorem path_iff (free : isMethod p f = false) (defined : Defined args m) :
    Path p (boundary args) (entry i f args k vs m) es t ↔
    ∃ xs vals out, Select args.zipIdx xs ∧ Groups m xs es vals out ∧
      t = atInvoke i f k vs xs vals out := by
  constructor
  · intro path
    have invert {xs : List Occurrence} (perm : xs.Perm args.zipIdx)
        (tail : Path p (args.map ticks).sum (.live (callCode i f xs ++ k) vs m) es t) :
        ∃ xs vals out, Select args.zipIdx xs ∧ Groups m xs es vals out ∧
          t = atInvoke i f k vs xs vals out := by
      have pick := select_iff.mpr perm
      obtain ⟨log,vals,out,h⟩ := defined xs pick
      obtain ⟨rfl,eq⟩ := (scheduled pick h).mp tail
      exact ⟨xs,vals,out,pick,h,eq⟩
    cases path with
    | cons step tail =>
      cases step with
      | call => exact invert (.refl _) tail
      | callOrder _ order => exact invert order.1 tail
  · rintro ⟨xs,vals,out,sel,h,rfl⟩
    exact realize free sel h

theorem steps_all_iff (free : isMethod p f = false) (defined : Defined args m) :
    Steps p .all (boundary args) (entry i f args k vs m) t ↔
    ∃ es xs vals out, Select args.zipIdx xs ∧ Groups m xs es vals out ∧
      t = atInvoke i f k vs xs vals out := by
  rw [steps_iff]
  exact exists_congr fun _ => path_iff free defined

/-- Values in *formal* order. A completed argument contributes at its
    original index, even when all expressions are syntactically identical. -/
def Parameters (order : List Nat) (results formal : Stack) : Prop :=
  formal.length = order.length ∧ ∀ j v, (j,v) ∈ order.zip results → formal[j]? = some v

private theorem lookup_member {pairs : List (Nat × Value)} {j : Nat} {v : Value}
    (nd : (pairs.map Prod.fst).Nodup) (mem : (j,v) ∈ pairs) :
    pairs.lookup j = some v := by
  induction pairs with
  | nil => cases mem
  | cons a tail ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | h
    · simp
    · have ne : j ≠ a.1 := by
        intro eq
        exact nd.1 (List.mem_map.mpr ⟨_,h,eq⟩)
      cases a
      simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,ih nd.2 h]

private theorem lookup_map {pairs : List (Nat × Value)} {indices : List Nat}
    (sub : indices ⊆ pairs.map Prod.fst) :
    indices.filterMap (fun j => pairs.lookup j) =
    indices.map (fun j => (pairs.lookup j).getD .unit) := by
  induction indices with
  | nil => rfl
  | cons j tail ih =>
    obtain ⟨a,h,ha⟩ := List.mem_map.mp (sub List.mem_cons_self)
    have yes : pairs.lookup j ≠ none := by
      intro no
      have ne := List.lookup_eq_none_iff.mp no a h
      simp [ha] at ne
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp yes
    rw [List.filterMap_cons,hv,List.map_cons,hv]
    exact congrArg (List.cons v) (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))

/-- The operational stack reversal and gather realize the independent
    position contract and leave the entire caller stack unchanged. -/
theorem gather_iff (sel : Select args.zipIdx xs) (groups : Groups m xs es vals out)
    (formal : Stack) :
    gather (xs.map Prod.snd) (vals.reverse ++ vs) = (formal,vs) ↔
      Parameters (xs.map Prod.snd) vals formal := by
  let order := xs.map Prod.snd
  let pairs := order.zip vals
  have len : order.length = vals.length := by simp [order,groups.length]
  have perm : order.Perm (List.range order.length) := by
    have h := (select_iff.mp sel).map Prod.snd
    rw [List.zipIdx_map_snd,← List.range_eq_range'] at h
    have l : order.length = args.length := by simpa [order] using h.length_eq
    rw [l]; exact h
  have fst : pairs.map Prod.fst = order := List.map_fst_zip (Nat.le_of_eq len)
  have nd : (pairs.map Prod.fst).Nodup := by rw [fst]; exact perm.symm.nodup List.nodup_range
  have sub : List.range order.length ⊆ pairs.map Prod.fst := by
    rw [fst]; exact fun _ h => perm.mem_iff.mpr h
  have rev : vals.reverse.length = order.length := by simp [len]
  change gather order _ = _ ↔ Parameters order _ _
  unfold gather
  simp only [List.take_left' rev,List.drop_left' rev,List.reverse_reverse,
    Prod.mk.injEq,and_true]
  rw [lookup_map sub]
  constructor
  · rintro rfl
    refine ⟨by simp,?_⟩
    intro j v mem
    have h : j ∈ order := fst ▸ (List.mem_map.mpr ⟨(j,v),mem,rfl⟩ : j ∈ pairs.map Prod.fst)
    rw [List.getElem?_map,List.getElem?_range (List.mem_range.mp (perm.mem_iff.mp h))]
    simp [lookup_member nd mem]
  · rintro ⟨length,atSlot⟩
    apply List.ext_getElem (by simp [length])
    intro j h hj
    obtain ⟨⟨q,v⟩,mem,eq⟩ := List.mem_map.mp (sub (List.mem_range.mpr (length ▸ hj)))
    change q = j at eq
    subst q
    have exactSlot := atSlot j v mem
    rw [List.getElem?_eq_getElem hj] at exactSlot
    rw [List.getElem_map,List.getElem_range,lookup_member nd mem]
    simp only [Option.getD_some]
    exact (Option.some.inj exactSlot).symm

/-- Legal source observations. No Step, stack, gather, or search appears here. -/
def Legal (args : List Expr) (m : Memory) (trace : List (Nat × Event))
    (formal : Stack) (out : Memory) : Prop :=
  ∃ xs es vals, Select args.zipIdx xs ∧ Groups m xs es vals out ∧
    tag (xs.map Prod.snd) es = trace ∧ Parameters (xs.map Prod.snd) vals formal

/-- Read the actual occurrence order from the pending invoke instruction. -/
def Observed (p : Program) (i : Info) (f : String) (args : List Expr)
    (k : Code) (vs : Stack) (m : Memory) (trace : List (Nat × Event))
    (formal : Stack) (out : Memory) : Prop :=
  ∃ order es stack,
    Path p (boundary args) (entry i f args k vs m) es
      (.live (.invoke i f order :: k) stack out) ∧
    tag order es = trace ∧ gather order stack = (formal,vs)

variable {trace : List (Nat × Event)} {formal : Stack}

theorem Legal.realized (h : Legal args m trace formal out) (free : isMethod p f = false) :
    Observed p i f args k vs m trace formal out := by
  obtain ⟨xs,es,vals,sel,groups,tags,values⟩ := h
  exact ⟨_,_,_,realize free sel groups,tags,(gather_iff sel groups formal).mpr values⟩

/-- N4861 [expr.call]/8. Equivalence includes addresses, loaded and stored
    integers, capture order, actual parameter values and final memory. -/
theorem observed_iff (free : isMethod p f = false) (defined : Defined args m) :
    Observed p i f args k vs m trace formal out ↔ Legal args m trace formal out := by
  refine ⟨?_,fun h => h.realized free⟩
  rintro ⟨order,es,stack,path,tags,values⟩
  obtain ⟨xs,vals,_,sel,groups,eq⟩ := (path_iff free defined).mp path
  cases eq
  exact ⟨xs,es,vals,sel,groups,tags,(gather_iff sel groups formal).mp values⟩

/-- One tag per event. Capture removes exactly one occurrence, including
    when all the source expressions and addresses coincide. -/
theorem Groups.tag_complete (h : Groups m xs es vals out) :
    (tag (xs.map Prod.snd) es).map Prod.snd = es := by
  induction h with
  | done => rfl
  | next first _ ih =>
    cases first <;> simp only [List.map_cons,List.cons_append,List.nil_append,tag,ih]

/-- A resolved call with one integer value parameter per expression.
    We stop just before binding the values or running the body. -/
structure ValueCall (p : Program) (f : String) (args : List Expr) : Prop where
  free : isMethod p f = false
  target : ∃ fn, p.funcs.find? (·.name == f) = some fn ∧
    fn.params.length = args.length ∧ ∀ param ∈ fn.params, param.ty = .int ∧ param.isRef = false

theorem ValueCall.events (call : ValueCall p f args) (defined : Defined args m) :
    Observed p i f args k vs m trace formal out ↔ Legal args m trace formal out :=
  observed_iff call.free defined

end Theseus.ArgumentEvents

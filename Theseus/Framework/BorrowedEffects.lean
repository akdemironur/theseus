import Theseus.Framework.BorrowedSweep

noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

open Logic.Indexed.Automatic
variable {α : Type} {F : Family α} {api : Protocol α} {p : Program} {m out : Memory}
  {s : Scope} {n j i k cost : Nat} {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName}
  {a b : Asset α} {ds rest : List (Asset α)} {xs ys : List Int} {ss : List Stmt}
  {id name loc : String} {answer z : Int}

def code (ss : List Stmt) := ss.map Instr.exec ++ [.leave,.endCall "main" .int]

def Plan (p : Program) (api : Protocol α) (s : Scope) (n : Nat)
    (ds : List (Asset α)) (ss : List Stmt) (answer : Int) :=
  Contract p api → ∀ γ m, Context api.family m s n ds →
    iprop(heap γ m ∗ Wallet api.family γ ds ⊢
      wp p (.live (code ss) [] m) [] (post answer))

theorem verify (spec : Contract p api)
    (entry : initial p = .live [.exec (.block ss),.endCall "main" .int] [] {})
    (body : Plan p api {} ({} : Memory).blocks.size [] ss answer) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  rw [entry]
  apply To.wp Arguments.block
  have h : Context api.family ({} : Memory).enter {} ({} : Memory).blocks.size [] := by
    refine ⟨rfl,rfl,rfl,Nat.one_ne_zero,by simp,?_⟩
    intro i b hb
    have lt : i < 1 := (Array.getElem?_eq_some_iff.mp hb).choose
    obtain rfl : i = 0 := by omega
    cases hb
  have proof := body spec γ _ h
  rw [Wallet] at proof
  refine BIBase.Entails.trans of_scalar (BIBase.Entails.trans ?_ proof)
  have enter : heap γ {} ⊢ heap γ ({} : Memory).enter := heap.transport (fun _ _ h => h) rfl
  iintro W
  ihave W := enter $$ W
  iframe

def site (m : Memory) (s : Scope) (id : String) : Site := ⟨id,m.blocks,s,[{}]⟩

theorem Context.before (h : Context F m s n ds) (id : String) :
    (site m s id).before = m := by simp [site,Site.before,← h.scopes]

theorem Context.add (h : Context F m s n ds) {u : Block}
    (simple : Library.ScalarExit.Simple u) (size : u.size = xs.length) (pure : u.arraySite = none) :
    Context F ((site m s id).install u) (declare s id n) (n+1) (.data n xs::ds) := by
  let out := (site m s id).install u
  have prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? := by
    intro j hj
    simp [out,site,Site.install,Array.getElem?_push,Nat.ne_of_lt hj]
  have rt : out.constantFloor = none := by
    simpa [Memory.constantFloor,h.scopes,out,site,Site.install] using h.runtime
  have self : out.blocks[n]? = some (some u) := by rw [← h.size]; exact Site.present _ _
  refine ⟨by simp [site,Site.install,Site.addr,declare,atSlot,h.size],rt,
    by simp [site,Site.install,h.size],Nat.succ_ne_zero _,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact ⟨h.positive,u,self,simple,size,pure⟩
    exact (h.valid _ mem).extend rt prior
  · intro j b hb
    by_cases hit : j = n
    · exact ⟨_,.head _,hit⟩
    have lt : j < n+1 := by
      have seen := (Array.getElem?_eq_some_iff.mp hb).choose
      simpa [site,Site.install,h.size] using seen
    obtain ⟨a,mem,slot⟩ := h.cover j b ((prior j (by rw [h.size]; omega)).symm.trans hb)
    exact ⟨a,.tail _ mem,slot⟩

private theorem Plan.declareData {stmt : String → Stmt} {block : Site → Block}
    (room : n < 2^31) (tail : Plan p api (declare s id n) (n+1) (.data n xs::ds) ss answer)
    (simple : ∀ t, Library.ScalarExit.Simple (block t))
    (size : ∀ t, (block t).size = xs.length) (plain : ∀ t, (block t).arraySite = none)
    (start : ∀ t : Site, t.blocks.size ≠ 0 → t.blocks.size < 2^31 →
      Exec p (stmt t.id) t.before (t.install (block t)))
    (issue : ∀ t : Site, ∀ γ, t.blocks.size ≠ 0 → t.before.constantFloor = none →
      heap γ t.before ⊢ |==> (heap γ (t.install (block t)) ∗
        owner γ t.blocks.size .auto .int xs.length ∗ slice γ t.addr 0 xs)) :
    Plan p api s n ds (stmt id::ss) answer := by
  intro spec γ m h
  let t := site m s id
  have nz : t.blocks.size ≠ 0 := h.size.symm ▸ h.positive
  have exec := start t nz (h.size.symm ▸ room)
  have give := issue t γ nz (by rw [show t.before = m from h.before _]; exact h.runtime)
  rw [show t.before = m from h.before _] at exec give
  have proof := tail spec γ _ (h.add (simple t) (size t) (plain t))
  rw [Wallet,Token,← h.size] at proof
  rw [show atSlot m.blocks.size = t.addr from rfl,show m.blocks.size = t.blocks.size from rfl] at proof
  apply To.wp (exec (code ss) [])
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,F⟩
  imod give $$ W with ⟨W,O,A⟩
  imodintro
  iapply proof
  iframe

theorem Plan.array (positive : 0 < j) (bound : j < 2^32) (room : n < 2^31)
    (tail : Plan p api (declare s id n) (n+1) (.data n (List.replicate j 0)::ds) ss answer) :
    Plan p api s n ds (Site.zeros id loc j::ss) answer := by
  refine Plan.declareData (stmt := fun id => Site.zeros id loc j)
    (block := fun _ => Site.active j ∅) room tail
    (fun _ => ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩) (fun _ => (List.length_replicate ..).symm)
    (fun _ => rfl) (fun _ nz space => Site.declareZeros nz space bound positive) ?_
  intro t γ nz rt
  rw [List.length_replicate]
  exact Site.zeroIssue nz rt

theorem Plan.scalar (fits : Fits z) (room : n < 2^31)
    (tail : Plan p api (declare s id n) (n+1) (.data n [z]::ds) ss answer) :
    Plan p api s n ds (Site.localInt id loc z::ss) answer := by
  exact Plan.declareData (stmt := fun id => Site.localInt id loc z)
    (block := fun t => t.liveInt z) room tail
    (fun _ => ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩) (fun _ => rfl) (fun _ => rfl)
    (fun _ nz space => Site.declareInt nz space fits) (fun _ _ nz rt => Site.intIssue nz rt)

variable {arg decl use : Info}

theorem Context.built (h : Context F m s n (.data i (List.replicate j 0)::ds))
    (made : Built F m out s id) (live : F.live ⟨id,n,i,j⟩ out) :
    Context F out (schedule s id n) (n + F.cost) (.object ⟨id,n,i,j⟩ x::ds) := by
  have plain : Plain m i j := by
    have hb : Plain m i (List.replicate j (0 : Int)).length := h.valid _ (.head _)
    simpa using hb
  have rt : out.constantFloor = none := by
    simpa [Memory.constantFloor,h.scopes,made.scopes,schedule,Memory.schedule,declare] using
      (show m.constantFloor = none from h.runtime)
  refine ⟨by rw [made.scopes,h.size],rt,by rw [made.size,h.size],
    by have := h.positive; omega,?_,?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | mem
    · exact ⟨live,plain.transport (made.prior _ plain.bound)⟩
    exact (h.valid _ (.tail _ mem)).extend rt made.prior
  · intro k b hb
    by_cases old : k < m.blocks.size
    · obtain ⟨u,mem,slot⟩ := h.cover k b ((made.prior k old).symm.trans hb)
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨_,.head _,Or.inr slot⟩
      exact ⟨_,.tail _ tail,slot⟩
    have upper : k ≤ n + F.width := by
      apply Nat.le_of_not_gt
      intro bad
      have lt := (Array.getElem?_eq_some_iff.mp hb).choose
      rw [made.retired _ (by rw [h.size]; omega) lt] at hb
      cases hb
    exact ⟨_,.head _,Or.inl ⟨by rw [h.size] at old; exact Nat.le_of_not_gt old,upper⟩⟩

def Located (s : Scope) (name : String) (j : Nat) := s.names.lookup name = some (atSlot j)

theorem Context.lookup (h : Context F m s n ds) (nameAt : Located s name i) :
    m.lookup name = .ok (.loc (atSlot i)) := by
  unfold Located at nameAt
  simp [Memory.lookup,h.scopes,nameAt,Pure.pure,Except.pure]

theorem decay (h : Plain m i j) (positive : 0 < j)
    (lookup : Located (declare s id m.blocks.size) name i) (ty : arg.ty = .ptr .int) :
    Eval p (.cast arg "ArrayToPointerDecay" (.var use name)) (destination F m s id)
      (.ptr (atSlot i)) (destination F m s id) := by
  obtain ⟨b,hb,_,size,site⟩ := h.block
  have seen : (destination F m s id).blocks[i]? = some (some b) := by
    simp [destination,Array.getElem?_push,Nat.ne_of_lt h.bound,hb]
  unfold Located at lookup
  have binding : (destination F m s id).lookup name = .ok (.loc (atSlot i)) := by
    simp [Memory.lookup,destination,lookup,Pure.pure,Except.pure]
  refine Eval.cast (Eval.var binding) (by decide) ?_
  rw [ty]
  change (destination F m s id).address (.loc (atSlot i)) = _
  simp [Memory.address,Memory.element,Memory.storageAt,atSlot,h.nz,seen,size,positive,site,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Plan.construct {cap : Info} (lookup : Located (declare s id n) name i)
    (selected : Select i ds (.data i (List.replicate j 0)) rest)
    (type : decl.ty = .record api.family.cls) (ptr : arg.ty = .ptr .int)
    (value : Theseus.literal cap z = .num j)
    (positive : 0 < j) (limit : j ≤ 2^30) (space : n + api.family.cost ≤ 2^31)
    (tail : Plan p api (schedule s id n) (n + api.family.cost)
      (.object ⟨id,n,i,j⟩ (api.family.init j)::rest) ss answer) :
    Plan p api s n ds (.seq [.decl ⟨id,.record api.family.cls,false⟩
      (.construct decl api.family.ctor [.cast arg "ArrayToPointerDecay" (.var use name),
        .lit cap z])]::ss) answer := by
  intro spec γ m ctx
  have h := ctx.perm selected.perm
  have plain : Plain m i j := by
    have hb : Plain m i (List.replicate j (0 : Int)).length := h.valid _ (.head _)
    simpa using hb
  have count : Eval p (.lit cap z) (destination api.family m s id)
      (.num j) (destination api.family m s id) := by rw [← value]; exact Eval.lit
  have action := spec.build ⟨id,n,i,j⟩ s m γ decl _ _ (code ss) [] h.scopes h.size type
    (decay (use := use) plain positive (by rw [h.size]; exact lookup) ptr) count
    (plain.range h.runtime) positive limit space
  have move := selected.get (F := api.family) (γ := γ)
  rw [Token,List.length_replicate] at move
  refine BIBase.Entails.trans (sep_mono_right move) ?_
  refine BIBase.Entails.trans ?_ (action [] (post answer)
    iprop(owner γ i .auto .int j ∗ Wallet api.family γ rest) ?_)
  · iintro ⟨W,⟨A,X⟩,F⟩
    iframe
  intro e out ev
  iintro ⟨W,⟨%facts,Q⟩,A,F⟩
  obtain ⟨rfl,rfl,made,live⟩ := facts
  simp only [resume,List.append_nil]
  iapply tail spec γ out (h.built made live)
  rw [Wallet,Token]
  iframe

variable {e l right : Expr} {expr other arg : Info} {v : Value} {next last : List (Asset α)}
  {reject : Stmt} {u : Int} {w : Nat}

def Effect (p : Program) (api : Protocol α) (s : Scope) (n : Nat) (ds : List (Asset α))
    (e : Expr) (v : Value) (i : Nat) (next : List (Asset α)) :=
  Contract p api → ∀ γ m k (Φ : Post), Context api.family m s n ds → Object.Ordinary k →
    (∀ out, Context api.family out s i next →
      iprop(heap γ out ∗ Wallet api.family γ next ⊢ wp p (.live k [v] out) [] Φ)) →
    iprop(heap γ m ∗ Wallet api.family γ ds ⊢ wp p (.live (.eval e :: k) [] m) [] Φ)

theorem Effect.literal (ok : Theseus.literal expr z = .num z) :
    Effect p api s n ds (.lit expr z) (.num z) n ds := by
  intro _ γ m k Φ ctx _ tail
  rw [← ok] at tail
  exact To.wp (Eval.lit k []) (tail m ctx)

/-- Read one live scalar from the wallet. A pure expression using that
    read must leave the memory and the complete wallet unchanged. -/
theorem Effect.ofRead (nameAt : Located s name j) (sel : Select j ds (.data j [z]) rest)
    (use : ∀ m, Eval p (.cast expr "LValueToRValue" (.var other name)) m (.num z) m →
      Eval p e m v m) : Effect p api s n ds e v n ds := by
  intro _ γ m k Φ ctx _ tail
  have get : heap γ m ∗ Wallet api.family γ ds ⊢
      ⌜∃ b, Slot m (atSlot j) b 0 .int .live (.num z)⌝ := by
    refine BIBase.Entails.trans (sep_mono_right sel.get) ?_
    rw [Token,slice]
    iintro ⟨W,⟨-,A,-⟩,-⟩
    iapply Indexed.agreement $$ [$W $A]
  iintro H
  ihave %found := get $$ H
  obtain ⟨b,cell⟩ := found
  have read : Eval p (.cast expr "LValueToRValue" (.var other name)) m (.num z) m :=
    Indexed.eval_read (Eval.var (ctx.lookup nameAt)) cell (by intro h; cases h)
  iapply (use m read k []).wp (tail m ctx) $$ H

theorem Effect.read (nameAt : Located s name j) (sel : Select j ds (.data j [z]) rest) :
    Effect p api s n ds (.cast expr "LValueToRValue" (.var other name)) (.num z) n ds :=
  ofRead (expr := expr) (other := other) nameAt sel (fun _ read => read)

theorem Effect.notTrue (step : Effect p api s n ds e (.num 1) i next) :
    Effect p api s n ds (.unary expr "!" false e) (.num 0) i next := by
  intro spec γ m k Φ h ordinary tail
  apply To.wp (t := .live (.eval e :: .unary expr "!" false :: k) [] m) (Segment.one rfl rfl)
  apply step spec γ m (.unary expr "!" false :: k) Φ h (fun m v => ordinary m v)
  exact fun out ctx => To.wp (Segment.one rfl rfl) (tail out ctx)

theorem Effect.no (left : Effect p api s n ds l (.num 0) i next)
    (rhs : Effect p api s i next right (.num 0) w last) :
    Effect p api s n ds (.binary expr "||" l right) (.num 0) w last := by
  intro spec γ m k Φ h ordinary tail
  apply To.wp (t := .live (.eval l :: .choose expr [.push (.num 1)] [.eval right] :: k) [] m)
    (Segment.one rfl rfl)
  apply left spec γ m (.choose expr [.push (.num 1)] [.eval right] :: k) Φ h (fun m v => ordinary m v)
  exact fun mid ctx => To.wp (Segment.one rfl rfl) (rhs spec _ _ _ _ ctx ordinary tail)

theorem Effect.equal (nameAt : Located s name j) (sel : Select j ds (.data j [u]) rest)
    (same : u = z) (lit : Theseus.literal arg z = .num z)
    (ord : Scalar.region? p ⟨.bool,.prvalue,loc⟩ "!=" (.cast expr "LValueToRValue" (.var other name)) (.lit arg z) = none) :
    Effect p api s n ds (.binary ⟨.bool,.prvalue,loc⟩ "!="
      (.cast expr "LValueToRValue" (.var other name)) (.lit arg z)) (.num 0) n ds := by
  subst u
  refine ofRead (expr := expr) (other := other) nameAt sel ?_
  intro m read
  refine Eval.binary read (by rw [←lit]; exact Eval.lit) rfl rfl ord ?_
  have ok : comparison "!=" z z = .ok (.num 0) := by simp [comparison,boolean]
  simp [binaryOp,show isAssign "!=" = false from rfl,binaryValue,integerOp,ok,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem ordinary (ss : List Stmt) : Object.Ordinary (code ss) := by
  intro m v
  induction ss with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Plan.guard (condition : Effect p api s n ds e (.num 0) i next)
    (tail : Plan p api s i next ss answer) :
    Plan p api s n ds (.branch e reject .skip :: ss) answer := by
  intro spec γ m h
  apply To.wp (t := .live (.eval e :: .choose e.info [.exec reject] [.exec .skip] :: code ss)
    [] m) (Segment.one rfl rfl)
  apply condition spec γ m (.choose e.info [.exec reject] [.exec .skip] :: code ss) _ h (fun m v => ordinary ss m v)
  exact fun out ctx => To.wp (To.step rfl rfl (Exec.skip (code ss) [])) (tail spec _ _ ctx)

theorem Plan.returnValue (value : Effect p api s n ds e (.num z) i next) (correct : z = answer)
    (finish : Return p api s i next answer) :
    Plan p api s n ds [.ret (some e)] answer := by
  subst z
  intro spec γ m h
  apply To.wp (t := .live (.eval e :: returning) [] m) (Segment.one rfl rfl)
  exact value spec γ m returning _ h (fun _ _ => rfl) (finish spec γ)

end Theseus.Framework.Borrowed

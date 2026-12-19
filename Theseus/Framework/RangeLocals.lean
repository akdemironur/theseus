import Theseus.Framework.RangeCall
import Theseus.Library.Reverse.ClientArray
import Theseus.Logic.ArrayOwnership
import Theseus.Logic.ReturnRules

/-! A main scope with owned arrays and scalar cells. Identifiers,
    allocation sites and current contents are tracked independently. -/

noncomputable section
namespace Theseus.Framework.Buffer.Caller
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

structure Object where
  id : String
  slot : Nat
  data : List Int

abbrev Ledger := List Object

def Object.name (d : Object) : String × Addr := (d.id,⟨d.slot,0⟩)

def lexical (ds : Ledger) : Scope :=
  {names := ds.map Object.name, owned := ds.map Object.slot}

def Tokens (γ : GName) (d : Object) :=
  iprop(owner γ d.slot .auto .int d.data.length ∗ slice γ ⟨d.slot,0⟩ 0 d.data)

def Holdings (γ : GName) : Ledger → Assertion
  | [] => iprop(emp)
  | d::ds => iprop(Tokens γ d ∗ Holdings γ ds)

def ScalarBlock (b : Block) := b.storage = .auto ∧ b.whole = none ∧ b.elements = none ∧
  b.pending = none ∧ b.fields = []

structure ScopeOK (m : Memory) (ds : Ledger) : Prop where
  names : m.scopes = [lexical ds,{}]
  live : ∀ j b, m.blocks[j]? = some (some b) → j ∈ (lexical ds).owned ∧ ScalarBlock b

def code (ss : List Stmt) := ss.map Instr.exec ++ [.leave,.endCall "main" .int]

def point (d : Object) (ds : Ledger) (m : Memory) : Memory :=
  ⟨m.blocks.setIfInBounds d.slot none,[lexical ds,{}]⟩

variable {p : Program} {m out : Memory} {ds : Ledger} {d v : Object} {γ : GName} {j : Nat}
  {xs : List Int} {id : String} {b : Block} {answer : Int} {e : Expr}

theorem pointOther (diff : j ≠ d.slot) :
    (point d ds m).blocks[j]? = m.blocks[j]? := by
  simp [point,Array.setIfInBounds]
  split <;> simp [Ne.symm diff]

theorem pointGone (cell : m.blocks[d.slot]? = some (some b)) :
    (point d ds m).blocks[d.slot]? = some none := by
  have lt := (Array.getElem?_eq_some_iff.mp cell).choose
  simp [point,Array.setIfInBounds,lt]

theorem ScopeOK.remove (s : ScopeOK m (d::ds)) (cell : m.blocks[d.slot]? = some (some b)) :
    ScopeOK (point d ds m) ds ∧ m.leave = (point d ds m).leave := by
  constructor
  · refine ⟨rfl,?_⟩
    intro i c h
    by_cases hit : i = d.slot
    · subst i; rw [pointGone cell] at h; cases h
    rw [pointOther hit] at h
    simpa [lexical,hit] using s.live _ _ h
  · obtain ⟨auto,whole,els,pending,fields⟩ := (s.live _ _ cell).2
    have retire : Memory.retire m.blocks.size m.blocks d.slot =
        m.blocks.setIfInBounds d.slot none := by
      have lt := (Array.getElem?_eq_some_iff.mp cell).choose
      cases size : m.blocks.size with
      | zero => omega
      | succ n => simp [Memory.retire,cell,whole,els,pending,fields]
    cases b
    simp only at auto
    subst_vars
    simp [Memory.leave,s.names,lexical,point,Memory.expire,cell,retire]

theorem cleanup (s : ScopeOK m ds) :
    heap γ m ∗ Holdings γ ds ⊢ |==> (heap γ m.leave ∗
      ⌜m.leave.scopes = [{}] ∧
        ∀ (j : Nat) (b : Block), m.leave.blocks[j]? ≠ some (some b)⌝) := by
  induction ds generalizing m with
  | nil =>
    have eq : m.leave.blocks = m.blocks := by simp [Memory.leave,s.names,lexical]
    have clean : ∀ (j : Nat) (b : Block), m.leave.blocks[j]? ≠ some (some b) := by
      intro i c h
      rw [eq] at h
      exact List.not_mem_nil (s.live _ _ h).1
    have runtime : m.leave.constantFloor = none := by
      simp [Memory.constantFloor,Memory.leave,s.names,lexical]
    iintro ⟨W,-⟩
    imodintro
    ihave W := heap.transport (fun _ _ h => eq.symm ▸ h) runtime $$ W
    iframe
    ipureintro
    exact ⟨by simp [Memory.leave,s.names,lexical],clean⟩
  | cons d ds ih =>
    rw [Holdings,Tokens]
    iintro ⟨W,⟨O,X⟩,F⟩
    ihave %own := owner_agreement $$ [$W $O]
    obtain ⟨c,hc⟩ := own
    obtain ⟨rest,eq⟩ := s.remove hc.present
    rw [eq]
    have release := retire_array (γ := γ) (xs := d.data) (g := 0)
      (out := point d ds m) hc (pointGone hc.present) (fun _ => pointOther) rfl
    imod release $$ [$W $O $X] with W
    iapply ih rest $$ [$W $F]

theorem finish (s : ScopeOK m ds) (read : Eval p e m (.num answer) m) :
    heap γ m ∗ Holdings γ ds ⊢
      wp p (.live (code [.ret (some e)]) [] m) [] (results (· = answer) (fun _ => False)) := by
  have plain : m.actions = [] := by simp [Memory.actions,s.names,lexical,Memory.interleaveExits]
  apply To.wp (Arguments.ret read)
  apply To.wp (Arguments.jumpScope plain)
  refine BIBase.Entails.trans ?_ wp_update
  iintro H
  imod cleanup s $$ H with ⟨W,%closed⟩
  imodintro
  have noOuter : m.leave.actions = [] := by
    simp [Memory.actions,closed.1,Memory.interleaveExits]
  iapply (Arguments.mainReturn noOuter).wp (wp_end ?_) $$ W
  iintro _
  unfold results
  ipureintro
  rfl


def site (id : String) : Site := ⟨id,({} : Memory).blocks,{},({} : Memory).scopes⟩
def home (id : String) := (site id).blocks.size
def table (id : String) (ds : Ledger) (xs : List Int) : Ledger :=
  ds ++ [⟨id,home id,xs⟩]
def charge (γ : GName) (id : String) (ds : Ledger) (n : Nat) :=
  iprop(owner γ (home id) .auto .int n ∗ Holdings γ ds)
def Owned (γ : GName) (id : String) (ds : Ledger) (xs : List Int) :=
  iprop(slice γ ⟨home id,0⟩ 0 xs ∗ charge γ id ds xs.length)

theorem Ownership : Owned γ id ds xs ⊢ Holdings γ (table id ds xs) := by
  induction ds with
  | nil =>
    simp only [table,List.nil_append,Holdings,Owned,charge,Tokens]
    iintro ⟨H,O,F⟩; iframe
  | cons d ds ih =>
    rw [show table id (d::ds) xs = d :: table id ds xs from rfl,Holdings]
    unfold Owned charge at ih ⊢
    rw [Holdings]
    iintro ⟨H,O,K,F⟩
    ihave assembled := ih $$ [$H $O $F]
    iframe

structure Ready (m : Memory) (id : String) (ds : Ledger) (xs : List Int) (slots : Nat) : Prop where
  scope : ScopeOK m (table id ds xs)
  count : m.blocks.size = slots
  block : ∃ b, m.blocks[home id]? = some (some b) ∧ b.ty = some .int ∧
    b.size = xs.length ∧ b.elements = none ∧ b.arraySite = none

variable {n k i : Nat} {ys : List Int} {key : String} {x : Int}

theorem Ready.lookup (r : Ready m id ds xs n) {a : Addr}
    (hit : (lexical (table id ds xs)).names.lookup key = some a) :
    m.lookup key = .ok (.loc a) := by
  simp [Memory.lookup,r.scope.names,hit,Pure.pure,Except.pure]

theorem Ready.range (r : Ready m id ds xs n) (bound : i + k ≤ xs.length) :
    Range m ⟨home id,i⟩ k := by
  obtain ⟨b,hb,ty,len,els,_⟩ := r.block
  exact ⟨Nat.one_ne_zero,⟨b,hb,ty,els,by simpa [len]⟩,
    by simp [Memory.constantFloor,r.scope.names,lexical]⟩

theorem Ready.after (r : Ready m id ds xs n)
    (step : Footprint m out ⟨home id,i⟩ k) (eq : ys.length = xs.length) :
    Ready out id ds ys (n+k) := by
  have same : lexical (table id ds xs) = lexical (table id ds ys) := by
    simp [lexical,table,Object.name]
  obtain ⟨b,hb,ty,len,els,site⟩ := r.block
  obtain ⟨cells,atRoot⟩ := step.buffer b hb
  refine ⟨⟨step.scopes.trans (by rw [r.scope.names,same]),?_⟩,by rw [step.size,r.count],
    ⟨_,atRoot,ty,len.trans eq.symm,els,site⟩⟩
  intro j c hc
  rw [← same]
  by_cases root : j = home id
  · subst j
    cases Option.some.inj (Option.some.inj (hc.symm.trans atRoot))
    exact r.scope.live _ b hb
  by_cases old : j < m.blocks.size
  · exact r.scope.live _ _ ((step.other _ old root).symm.trans hc)
  have lt := (Array.getElem?_eq_some_iff.mp hc).choose
  rw [step.retired _ (by omega) lt] at hc
  cases hc

def ClientPlan (p : Program) (id : String) (ds : Ledger) (xs : List Int) (slots : Nat)
    (ss : List Stmt) (answer : Int) : Prop :=
  ∀ γ m, Ready m id ds xs slots →
    iprop(heap γ m ∗ Owned γ id ds xs ⊢
      wp p (.live (code ss) [] m) [] (results (· = answer) (fun _ => False)))


variable {ss : List Stmt} {info : Info}

def Main (p : Program) (body : List Stmt) (answer : Int) : Prop :=
  ∀ γ, iprop(heap γ {} ⊢ wp p (.live [.exec (.block body), .endCall "main" .int] [] {})
    [] (results (· = answer) (fun _ => False)))

theorem verify (entry : initial p = .live [.exec (.block ss), .endCall "main" .int] [] {})
    (body : Main p ss answer) : VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  rw [entry]
  exact BIBase.Entails.trans of_scalar (body γ)

def contents (es : List Expr) := es.map fun e => match e with | .lit _ z => z | _ => 0
def sites (es : List Expr) (i : Nat) := ((es.map fun e => e.info.atLoc)[i]?).getD ""

theorem Main.array {param : Param} {es : List Expr}
    (cert : Stmt.seq [.arrayDecl param (.initList info es)] =
      Site.statement param.id info.atLoc (sites es) (contents es))
    (size : (contents es).length < 2^32)
    (positive : 0 < (contents es).length)
    (fits : ∀ z ∈ contents es, Fits z)
    (continueWith : ClientPlan p param.id [] (contents es) (home param.id + 1) ss answer) :
    Main p (.seq [.arrayDecl param (.initList info es)] :: ss) answer := by
  rw [cert]
  intro γ
  apply To.wp Arguments.block
  have nz : (site param.id).blocks.size ≠ 0 := Nat.one_ne_zero
  apply To.wp (Site.execute nz (by change 1 < 2^31; decide) size positive fits (code ss) [])
  have enter : heap γ {} ⊢ heap γ (site param.id).before := heap.transport (fun _ _ h => h) rfl
  have issue := fresh_array (γ := γ) (m := (site param.id).before) (by rfl)
    (Site.allocation nz (contents es)) (fun _ _ h => Site.slot nz rfl h)
    ((site param.id).old _) rfl
  have init : Ready ((site param.id).after (contents es)) param.id [] (contents es)
      (home param.id+1) := by
    refine ⟨⟨rfl,?_⟩,rfl,⟨_,(site param.id).present _,rfl,rfl,rfl,rfl⟩⟩
    intro j c seen
    have lt : j < 2 := (Array.getElem?_eq_some_iff.mp seen).choose
    have slot : j = home param.id := by
      change j = 1
      by_cases zero : j = 0
      · subst j; cases seen
      omega
    subst j
    have eq : some (some (Site.result (contents es))) = some (some c) := seen
    cases Option.some.inj (Option.some.inj eq)
    exact ⟨List.Mem.head _,rfl,rfl,rfl,rfl,rfl⟩
  refine BIBase.Entails.trans enter (BIBase.Entails.trans ?_ wp_update)
  iintro W
  imod issue $$ W with ⟨W,O,H⟩
  imodintro
  iapply continueWith _ _ init
  simp only [Owned,charge,Holdings,home]
  iframe


def scalar (key : String) (n : Nat) (value : Option Value) : Block :=
  Binding.block ⟨key,n,.int,value,false⟩

theorem ClientPlan.bind (room : n < 2^31) (literal : Theseus.literal info x = .num x)
    (next : ClientPlan p id (⟨key,n,[x]⟩::ds) xs (n+1) ss answer) :
    ClientPlan p id ds xs n (.seq [.decl ⟨key,.int,false⟩ (.lit info x)] :: ss) answer := by
  intro γ m r
  let s : Site := ⟨key,m.blocks,lexical (table id ds xs),[{}]⟩
  let b := scalar key n (some (.num x))
  let out := s.install b
  obtain ⟨c,hc,typed⟩ := r.block
  have lt : home id < m.blocks.size := (Array.getElem?_eq_some_iff.mp hc).choose
  have nz : m.blocks.size ≠ 0 := by omega
  have space : ¬ m.blocks.size ≥ 2^31 := Nat.not_le.mpr (r.count.symm ▸ room)
  have reserve : m.reserveLocal ⟨key,.int,false⟩ =
      .ok (s.install (scalar key n none),s.addr) := by
    simp [Memory.reserveLocal,Memory.reserve,space,r.scope.names,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
    rfl
  have write : (s.install (scalar key n none)).initScalar s.addr (Theseus.literal info x) =
      .ok out := by
    simp [literal,s,out,b,Site.install,Site.addr,scalar,Binding.block,Memory.initScalar,
      Memory.element,Memory.storageAt,nz,Bind.bind,Except.bind,Pure.pure,Except.pure,
      Array.setIfInBounds,Array.set_push]
  have entry : Ready out id (⟨key,n,[x]⟩::ds) xs (n+1) := by
    refine ⟨⟨?_,?_⟩,by simp [out,s,Site.install,r.count],⟨c,s.old b _ _ hc,typed⟩⟩
    · simp [out,s,Site.install,lexical,table,Object.name,Site.addr,r.count]
    intro j u hu
    by_cases hit : j = m.blocks.size
    · subst j
      cases Option.some.inj (Option.some.inj (hu.symm.trans (s.present b)))
      exact ⟨r.count.symm ▸ List.Mem.head _,rfl,rfl,rfl,rfl,rfl⟩
    have old : m.blocks[j]? = some (some u) := by
      simpa [out,s,Site.install,Array.getElem?_push,hit] using hu
    obtain ⟨mem,pure⟩ := r.scope.live _ _ old
    exact ⟨List.mem_cons_of_mem _ mem,pure⟩
  have issue : heap γ m ⊢ |==> (heap γ out ∗ owner γ n .auto .int 1 ∗
      slice γ ⟨n,0⟩ 0 [x]) := by
    rw [← r.count]
    refine fresh_array (b := b) (xs := [x]) (by simp) ⟨nz,s.present _,rfl,rfl,rfl⟩
      ?_ (s.old b) rfl
    rintro (_|i) z hz
    · simp at hz
      subst z
      exact ⟨nz,s.present _,by change 0 < 1; decide,rfl,rfl,rfl,rfl,trivial,rfl⟩
    simp at hz
  apply To.wp (Arguments.seq.trans (Arguments.declLit reserve write))
  change heap γ m ∗ Owned γ id ds xs ⊢ wp p (.live (code ss) [] out) [] (results (· = answer) (fun _ => False))
  refine BIBase.Entails.trans ?_ wp_update
  unfold Owned charge
  iintro ⟨W,X,O,F⟩
  imod issue $$ W with ⟨W,L,V⟩
  imodintro
  iapply next _ _ entry
  simp only [Owned,charge,Holdings,Tokens,List.length_cons,List.length_nil]
  iframe

end Theseus.Framework.Buffer.Caller

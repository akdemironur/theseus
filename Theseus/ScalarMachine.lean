import Theseus.ScalarChoices
import Theseus.ScalarFragment
import Theseus.Exceptions

namespace Theseus.Scalar

/-- Execute a single reduction using the same primitive instructions,
memory and call frames as the enclosing program. The continuation holds
all other work in the region, including already computed operand values. -/
def launch (k : Code) (vs : Stack) (m : Memory) (pick : Pick) : State :=
  let next := Instr.resumeScalar pick.2 :: k
  match pick.1 with
  | .eval e => .live (.eval e :: next) vs m
  | .apply (.cast i kind) v => .live (.cast i kind :: next) (v :: vs) m
  | .apply (.invoke i f) v => .live (.invoke i f [0] :: next) (v :: vs) m
  | .combine (.free i op) l r | .combine (.ordered i op) l r =>
    .live (.binary i op false :: next) (r :: l :: vs) m
  | .combine (.logical ..) _ r => .live next (r :: vs) m
  | .short (.logical i _) l =>
    .live (.choose i [.push (boolean true)] [.push (boolean false)] :: next) (l :: vs) m
  | .short _ _ => invalid "invalid short-circuit context"

/-- A thrown exception crossing the selection site loses the *whole*
region. User cleanup and handler instructions in k remain active. -/
theorem discard (ex : ExceptionObject) (c : Context) (k : Code) :
    nextUnwind ex (.resumeScalar c :: k) = nextUnwind ex k := rfl

inductive Resume (c : Context) (k : Code) (m : Memory) : Stack → State → Prop where
  | empty : Resume c k m [] (invalid "missing scalar result")
  | done : c.fill v = .done w → Resume c k m (v :: vs) (.live k (w :: vs) m)
  | next : Ready false (c.fill v) a d →
      Resume c k m (v :: vs) (launch k vs m (a,d))

def resume (c : Context) (k : Code) (m : Memory) : Stack → State
  | [] => invalid "missing scalar result"
  | v :: vs =>
    let t := c.fill v
    match t.result? with
    | some w => .live k (w :: vs) m
    | none =>
      match choices false t with
      | [] => invalid "no ready scalar action"
      | pick :: _ => launch k vs m pick

theorem resume_iff : Resume c k m vs out ↔ resume c k m vs = out := by
  constructor
  · intro h
    cases h with
    | empty => rfl
    | done he => simp [resume, he, Term.result?]
    | next hr =>
      obtain ⟨a,d,_,hf,_⟩ := fixed_first hr.unfinished
      have mem := choices_complete hr
      rw [hf] at mem
      cases List.mem_singleton.mp mem
      simp [resume, hr.unfinished, hf]
  · rintro rfl
    cases vs with
    | nil => exact .empty
    | cons v vs =>
      cases hv : (c.fill v).result? with
      | some w =>
        simp only [resume, hv]
        exact .done (Term.result_iff.mp hv)
      | none =>
        obtain ⟨a,d,_,hf,_⟩ := fixed_first hv
        simp only [resume, hv, hf]
        exact .next (choices_sound (by rw [hf]; exact .head _))

def entries (p : Program) (i : Info) (op : String) (l r : Expr)
    (k : Code) (vs : Stack) (m : Memory) : List State :=
  match region? p i op l r with
  | none => []
  | some t => (choices true t).map (launch k vs m)

theorem entries_iff : s ∈ entries p i op l r k vs m ↔
    ∃ t a c, Region p i op l r t ∧ Ready true t a c ∧ launch k vs m (a,c) = s := by
  simp only [entries, ← region_iff, ← mem_choices_iff]
  split
  · rename_i hn
    simp [hn]
  · rename_i t ht
    simp [ht, Prod.exists]

def more (c : Context) (v : Value) (k : Code) (vs : Stack) (m : Memory) : List State :=
  (choices true (c.fill v)).tail.map (launch k vs m)

theorem more_sound (h : s ∈ more c v k vs m) :
    ∃ a d, Ready true (c.fill v) a d ∧ launch k vs m (a,d) = s := by
  obtain ⟨⟨a,d⟩,mem,rfl⟩ := List.mem_map.mp h
  exact ⟨_, _, choices_sound (List.mem_of_mem_tail mem), rfl⟩

theorem more_complete (h : Ready true (c.fill v) a d) :
    Resume c k m (v :: vs) (launch k vs m (a,d)) ∨
    launch k vs m (a,d) ∈ more c v k vs m := by
  obtain ⟨b,f,tail,hf,ha⟩ := fixed_first h.unfinished
  have mem := choices_complete h
  rw [ha] at mem
  rcases List.mem_cons.mp mem with eq | hm
  · cases eq
    exact .inl (.next (choices_sound (by rw [hf]; exact .head _)))
  · right
    unfold more
    rw [ha]
    exact List.mem_map.mpr ⟨_, hm, rfl⟩

end Theseus.Scalar

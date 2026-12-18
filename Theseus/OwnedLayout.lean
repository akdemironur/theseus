import Theseus.Owned

/-! Across a lifetime change a scalar can have an entirely new value,
and a reference can be rebound. By-value field IDs, offsets, types and
addresses must still lead to the same slots. Released storage leaves an
irreversible tombstone. -/
namespace Theseus.Owned

def containsField (ys : List Member) (f : Member) : Bool :=
  ys.any fun h => decide (f.id = h.id ∧ f.offset = h.offset ∧
    f.isRef = h.isRef ∧ f.binding = h.binding)

def layout (m n : Memory) : Bool :=
  m.blocks.toList.zipIdx.all fun (old,i) =>
    match old,n.blocks[i]? with
    | _, some none => true
    | some x, some (some y) => !tracked x ||
      (decide (x.ty = y.ty ∧ x.storage = y.storage) && y.scalarPrefix.isNone &&
       x.fields.all fun f => f.isRef || containsField y.fields f)
    | _,_ => false

def Retains (x y : Block) : Prop :=
  x.ty = y.ty ∧ x.storage = y.storage ∧
  (x.scalarPrefix = none → y.scalarPrefix = none) ∧
  ∀ f ∈ x.fields, f.isRef = false → f ∈ y.fields

structure Layout (m n : Memory) : Prop where
  dead : ∀ (i : Nat), m.blocks[i]? = some none → n.blocks[i]? = some none
  kept : ∀ (i : Nat) x, m.blocks[i]? = some (some x) → Tracked x →
    n.blocks[i]? = some none ∨ ∃ y, n.blocks[i]? = some (some y) ∧ Retains x y

variable {m n out : Memory} {x y z : Block} {i j : Nat}

theorem layout_sound (ok : layout m n = true) : Layout m n := by
  have get (i : Nat) (o : Option Block) (hx : m.blocks[i]? = some o) :=
    List.all_eq_true.mp ok (o,i)
      (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hx))
  constructor
  · intro i hx
    have good := get _ _ hx
    cases hy : n.blocks[i]? with
    | none => simp [hy] at good
    | some y => cases y <;> simp_all
  · intro i x hx tr
    have good := get _ _ hx
    cases hy : n.blocks[i]? with
    | none => simp [hy] at good
    | some y =>
      cases y with
      | none => exact .inl rfl
      | some y =>
        simp [hy,tracked_iff.mpr tr,List.all_eq_true] at good
        obtain ⟨⟨⟨ty,kind⟩,ordinary⟩,members⟩ := good
        refine .inr ⟨_,rfl,ty,kind,fun _ => ordinary,fun f mem ref => ?_⟩
        have found := (members f mem).resolve_left (by simp [ref])
        obtain ⟨g,hg,same⟩ := List.any_eq_true.mp found
        have eq : f = g := by
          cases f; cases g
          simp only [decide_eq_true_eq] at same
          obtain ⟨rfl,rfl,rfl,rfl⟩ := same
          rfl
        exact eq.symm ▸ hg

theorem Retains.tracked (h : Retains x y) (tr : Tracked x) : Tracked y := by
  simpa only [Tracked,Lifetime.IsRecord,h.1,h.2.1] using tr

theorem Layout.refl (m : Memory) : Layout m m :=
  ⟨fun _ h => h,fun _ _ h _ => .inr ⟨_,h,rfl,rfl,id,fun _ mem _ => mem⟩⟩

theorem Layout.trans (a : Layout m n) (b : Layout n out) : Layout m out := by
  refine ⟨fun i h => b.dead i (a.dead i h),?_⟩
  intro i x hx tr
  rcases a.kept _ _ hx tr with gone | ⟨y,hy,xy⟩
  · exact .inl (b.dead _ gone)
  rcases b.kept _ _ hy (xy.tracked tr) with gone | ⟨z,hz,yz⟩
  · exact .inl gone
  exact .inr ⟨_,hz,xy.1.trans yz.1,xy.2.1.trans yz.2.1,
    yz.2.2.1 ∘ xy.2.2.1, fun f mem ref => yz.2.2.2 _ (xy.2.2.2 f mem ref) ref⟩

/-- The path labels retain the actual declaration, location and offset.
The final slot has type t. No ownership edge follows a reference. -/
inductive Route (m : Memory) : Nat → List Member → Nat → Ty → Prop where
  | here {i : Nat} {x : Block} : m.blocks[i]? = some (some x) → Tracked x → x.scalarPrefix = none → x.ty = some t → Route m i [] i t
  | via {i j : Nat} {x : Block} {a : Addr} : m.blocks[i]? = some (some x) → Tracked x → f ∈ x.fields → f.isRef = false →
      f.binding = some a → Route m a.block fs j t → Route m i (f :: fs) j t

theorem Route.contained (route : Route m i fs j t) : Lifetime.Contained m i j := by
  induction route with
  | here => exact .self
  | via slot _ mem ref bind _ ih => exact .field slot ⟨_,mem,_,bind,ref,rfl⟩ ih

theorem Layout.route (h : Layout m n) (fn : Forest n)
    (old : Route m i fs j t) (retained : n.blocks[i]? = some (some y)) :
    Route n i fs j t := by
  induction old generalizing y with
  | here slot tr plain ty =>
    rcases h.kept _ _ slot tr with gone | ⟨_,found,keep⟩
    · simp [retained] at gone
    exact .here found (keep.tracked tr) (keep.2.2.1 plain) (keep.1.symm.trans ty)
  | via slot tr mem ref bind _ ih =>
    rcases h.kept _ _ slot tr with gone | ⟨_,found,keep⟩
    · simp [retained] at gone
    have present := keep.2.2.2 _ mem ref
    obtain ⟨_,_,eq,_,_,child,_⟩ := (fn _ _ found (keep.tracked tr)).children _ present ref
    rw [bind] at eq
    cases eq
    exact .via found (keep.tracked tr) present ref bind (ih child)

end Theseus.Owned

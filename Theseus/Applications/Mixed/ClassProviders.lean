import Theseus.Applications.Mixed.ClassModels
import Theseus.Applications.Mixed.List
import Theseus.Applications.Mixed.Methods
import Theseus.Framework.Automatic.Restriction

/-! Interpret the public models using the two existing implementation
proofs. These arguments remain independent of the caller syntax. -/
noncomputable section
namespace Theseus.Applications.Mixed
open Framework.Automatic Library Logic

namespace Chains

def nodes (xs : Model) : List IntList.Node := xs.map fun n => ⟨n.1,n.2⟩

def binding (a : Class.Object Model) := Lists.Binding.chain ⟨a.id,a.root⟩ (nodes a.model)

theorem layout (V : IntList.View) : Class.Embeds shape (Lists.table V) binding := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,fun _ => rfl,?_⟩
  · intro a
    simp only [Lists.table,binding,Lists.Binding.owned,Lists.payload,nodes,
      List.flatMap_map,Class.Shape.owned,shape]
  intro a
  change 2 + (nodes a.model).length = 2 + a.model.length
  simp [nodes]

theorem laws {p : Program} {V : IntList.View} (spec : IntList.Spec p V) :
    let w := (layout V).view
    WithInt p (Class.table w) ∧ Class.DefaultCtor p w ∧
      Class.IntCall p w insert ∧ Class.Query p w vacant := by
  have h := (layout V).inclusion
  refine ⟨⟨h.drop (Lists.discharge spec.destroy)⟩,⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
  · intro i n id ty room
    apply h.introduce
    exact declare spec.construct ty room
  · intro i l id pos arg a n x fit _ room
    apply h.invoke
    exact push (s := ⟨a.id,a.root⟩) (xs := nodes a.model) (pos := pos)
      (l := l) spec.invoke fit room
  · intro i l id pos arg a n _ room
    apply h.invoke
    have claim := @empty V p ⟨a.id,a.root⟩ (nodes a.model) n i l id arg pos spec.invoke room
    have eq : (nodes a.model).isEmpty = a.model.isEmpty := by simp [nodes]
    rw [eq] at claim
    exact @claim

end Chains

namespace Owner

def binding (a : Class.Object Model) : Unique.Item := ⟨⟨a.id,a.root,a.model.1⟩,a.model.2⟩

theorem layout (V : Unique.View) : Class.Embeds shape (table V) binding :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem laws {p : Program} {V : Unique.View} (spec : Unique.Spec p V) :
    let w := (layout V).view
    WithInt p (Class.table w) ∧ Class.DefaultCtor p w ∧ Class.Query p w target := by
  have h := (layout V).inclusion
  refine ⟨⟨h.drop (discharge spec.destroy)⟩,⟨?_⟩,⟨?_⟩⟩
  · intro i n id ty room
    apply h.introduce
    exact empty spec.empty ty room
  · intro i l id pos arg a n _ room
    apply h.invoke
    exact get (s := ⟨a.id,a.root,a.model.1⟩) (h := a.model.2) (k := l)
      (i := ⟨.ptr Unique.ty,.prvalue,pos⟩) (l := ⟨Unique.ty,.lvalue,arg⟩) spec.get rfl rfl room

end Owner

end Theseus.Applications.Mixed

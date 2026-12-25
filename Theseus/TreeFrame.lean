import Theseus.ClassStorage
import Theseus.NestedSlot

namespace Theseus.Memory

private theorem ChildSlot.frame {m out : Memory} {x : Addr}
    (edge : ChildSlot m a f t x c) (keep : out.blocks[x.block]? = m.blocks[x.block]?) :
    ChildSlot out a f t x c :=
  {edge with present := keep.trans edge.present}

/-- The shape of a class depends only on its ordinary descendants.
    Split the preorder traversal at each sibling boundary. A reference
    contributes no blocks and places no condition on its referent. -/
private theorem recordShape_frame {m out : Memory}
    (shape : RecordShape m p fuel a b r ids)
    (keep : ∀ j ∈ ids, out.blocks[j]? = m.blocks[j]?) :
    RecordShape out p fuel a b r ids := by
  induction fuel generalizing a b r ids with
  | zero => cases shape
  | succ n ih =>
    obtain ⟨v, virt, vars, base, members⟩ := shape
    refine ⟨v, virt, vars, base, ?_⟩
    generalize b.fields = fs, r.fields = ts at members ⊢
    induction members with
    | nil => exact .nil
    | @cons f t first fs ts rest head _ tail =>
      have front : ∀ j ∈ first, out.blocks[j]? = m.blocks[j]? :=
        fun j mem => keep j (List.mem_append_left _ mem)
      refine .cons ?_ (tail fun j mem => keep j (List.mem_append_right _ mem))
      cases head with
      | reference ok ref scalar => exact .reference ok ref scalar
      | scalar ok ref edge scalar dtor empty =>
        exact .scalar ok ref (edge.frame (front _ List.mem_cons_self)) scalar dtor empty
      | record ok ref edge ty found dtor nested =>
        exact .record ok ref (edge.frame (front _ List.mem_cons_self)) ty found dtor
          (ih nested fun j mem => front j (List.mem_cons_of_mem _ mem))

theorem NestedSlot.root {m : Memory} {id name : String} {key : ClassKey}
    (slot : NestedSlot p m id name key ids) :
    ∃ b, m.blocks[key.addr.block]? = some (some b) := by
  obtain ⟨owner, _⟩ := slot
  cases owner with
  | localSlot _ hb => exact ⟨_, hb⟩

/-- Preserving the owner's lexical registration and its entire subtree
    suffices to transport the same storage key and ordered descendants. -/
theorem NestedSlot.congr {m out : Memory} {id name : String} {key : ClassKey}
    (slot : NestedSlot p m id name key ids) (scopes : out.scopes = m.scopes)
    (keep : ∀ j ∈ key.addr.block :: ids, out.blocks[j]? = m.blocks[j]?) :
    NestedSlot p out id name key ids := by
  obtain ⟨owner, ⟨nested, tree, distinct⟩⟩ := slot
  have members := recordShape_frame tree
    (fun j mem => keep j (List.mem_cons_of_mem _ mem))
  refine .owned ?_ (.checked nested members distinct)
  cases owner with
  | localSlot hx hb hr rt nz ix kind own ty len elems pos arr pref due =>
    refine .localSlot ?_ ((keep _ List.mem_cons_self).trans hb) hr ?_ nz ix kind own ty
      len elems pos arr pref ?_
    · simpa only [lookup, scopes] using hx
    · simpa only [inConstant, constantFloor, scopes] using rt
    · simpa only [scheduled, scopes] using due

private theorem filterMap_eq_of_mem {xs : List α} {f g : α → Option β}
    (same : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  simpa only [List.filterMap_map, Function.id_comp] using
    congrArg (List.filterMap id) (List.map_congr_left same)

/-- The reverse-order cleanup list consults only ordinary direct fields.
    It is independent of both the scopes and every external referent. -/
theorem NestedSlot.exits {m out : Memory} {id name : String} {key : ClassKey}
    (slot : NestedSlot p m id name key ids)
    (keep : ∀ j ∈ key.addr.block :: ids, out.blocks[j]? = m.blocks[j]?) :
    out.memberActions (.loc key.addr) = m.memberActions (.loc key.addr) := by
  cases slot with
  | @owned b r _ owner fields =>
    have root : m.blocks[key.addr.block]? = some (some b) := by cases owner; assumption
    have single : b.elements = none := by cases owner; assumption
    simp only [memberActions, keep _ List.mem_cons_self, root, single, fieldActions]
    apply filterMap_eq_of_mem
    intro f mem
    cases ref : f.isRef with
    | true => rfl
    | false =>
      cases bind : f.binding with
      | none => rfl
      | some a =>
        have owns : ownsField b a.block = true :=
          List.any_eq_true.mpr ⟨f, List.mem_reverse.mp mem, by simp [ref, bind]⟩
        have change := keep _ (List.mem_cons_of_mem _ (fields.covers owns))
        simp only [Bind.bind, Option.bind_some, change]

end Theseus.Memory

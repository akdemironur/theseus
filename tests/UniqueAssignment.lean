import Theseus.Library.Unique.Assignment

open Theseus Theseus.Logic Theseus.Library.Unique

variable {p : Program} {m : Memory} {s d : Site} {q : Point}
  {i : Info} {vs : Stack} {x y : Nat}

-- The explicit self-move policy preserves the pointee and returns *this.
example (link : Header.Linked library p) (h : Ready m s q)
    (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live [.invoke i assignName [0,1]] (.loc s.loc :: .ptr s.loc :: vs) m)
      (.live [] (.loc s.loc :: vs) (Library.Method.padded m 1)) ∧
    Ready (Library.Method.padded m 1) s q :=
  ⟨assign_self link h rfl (fun _ _ => rfl) room,h.padded 1⟩

-- Moving an owner into another live owner retires the old allocation.
example (link : Header.Linked library p) (dst : Ready m s (some x))
    (src : Ready m d (some y)) (ne : s.root ≠ d.root) (apart : x ≠ y)
    (room : m.blocks.size + 5 ≤ 2^31) :
    let out := assignMem m s d (some x) (some y)
    To p (.live [.invoke i assignName [0,1]] (.loc d.loc :: .ptr s.loc :: vs) m)
      (.live [] (.loc s.loc :: vs) out) ∧ out.blocks[x]? = some none ∧
    Ready out s (some y) ∧ Ready out d none := by
  have disjoint : ∀ j, some x = some j → some y ≠ some j := by
    intro j hx
    exact fun eq => apart (Option.some.inj (hx.trans eq.symm))
  exact ⟨assign link dst src ne disjoint rfl (fun _ _ => rfl) room,
    (assign_post dst src ne).freed x rfl,assign_ready dst src ne disjoint⟩

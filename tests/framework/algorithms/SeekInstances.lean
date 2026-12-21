import SeekRuns
import Theseus.Applications.Seek.SelectedAt

namespace Theseus.Tests.SeekSchema
open Framework Algorithm Applications.Seek Library Library.Search Logic Logic.Indexed

def input (c : Selection) (mode : Mode) :=
  @schema (locations c) c.template (symbols c) mode

theorem success (c : Selection) (mode : Mode) : Algorithm.Checked library (input c mode) :=
  letI := locations c
  expand mode (selectedAt c)

theorem contract {p : Program} (link : Header.Linked library p) (c : Selection) :
    Spec p c.template :=
  letI := locations c
  realize (distinct c) (fun mode => (success c mode).link link) c.layout

theorem operations (c : Selection) (mode : Mode) {w : Window c.template} {m : Memory}
    (h : Inputs w m) (space : m.blocks.size + mode.width ≤ 2^31) :
    ∃ f, @Operations (locations c) _ library w ((symbols c).locals mode) mode m f ∧
      @Runs (locations c) _ library w ((symbols c).locals mode) mode m f :=
  letI := locations c
  dictionaries (distinct c) (success c) c.layout h space

def ordinal : Selection → Nat
  | .int2 => 0
  | .int4 => 1
  | .uint2 => 2
  | .uint4 => 3

def index (c : Selection) (mode : Mode) :=
  (match mode with | .raw => 20 | .object => 16) + ordinal c

def decl (c : Selection) (mode : Mode) : Definition library :=
  ⟨c.template.fn mode,(input c mode).fn,(success c mode).body⟩

theorem position (c : Selection) (mode : Mode) :
    library.funcs[index c mode]? = some (decl c mode).fn := by
  cases c <;> cases mode <;> rfl

def root (c : Selection) (mode : Mode) : Lean.Name :=
  Lean.Name.num ``decl (index c mode)

def record (c : Selection) (mode : Mode) (h : Hole) (mem : h ∈ (input c mode).holes) :
    Occurrence.At library ⟨root c mode,h.path⟩ (c.template.fn mode)
      (decl c mode).signature (index c mode) (.expr h.term) :=
  (success c mode).atHole (root c mode) (decl c mode) rfl _ (position c mode) h mem

theorem access (c : Selection) (mode : Mode) {w : Window c.template} {m : Memory}
    (h : Inputs w m) (space : m.blocks.size + mode.width ≤ 2^31) :
    ∃ f : Nat → Memory, ∀ i count, i < w.last →
      (Method.padded (f i) count).blocks.size + mode.extra 1 ≤ 2^31 →
      ∃ e, (Occurrence.Node.stmt (decl c mode).fn.body).atPath [2,0,1,0,0] = some (.expr e) ∧
        let pre := Method.padded (f i) count
        let post := Method.padded pre (mode.extra 1)
        OrdinaryEval library e pre (.loc (w.owner.addr i)) post ∧
          post.blocks.size = pre.blocks.size + mode.extra 1 := by
  letI := locations c
  obtain ⟨f,_,laws⟩ := operations c mode h space
  refine ⟨f,?_⟩
  intro i count lt room
  let op := currentHole c.template ((symbols c).locals mode) mode
  have member : op ∈ (input c mode).holes := by simp [input,schema,holes,op]
  have atSite := (record c mode op member).resolves
  exact ⟨op.term,atSite,checkedRead (success c mode) laws (decl c mode) rfl i count lt room atSite⟩

end Theseus.Tests.SeekSchema

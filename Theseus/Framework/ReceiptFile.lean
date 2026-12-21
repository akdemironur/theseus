import Theseus.Framework.Receipt
import Lean

/-! A bounded, canonical data channel. The importer produces literal
    data only. Neither paths to plugins nor tactic scripts occur in the
    grammar. Matching metadata is additional to the typed trace proof. -/
namespace Theseus.Framework.Revalidate
open Lean

structure Profile where
  subject : String
  inputs : String
  source : List String
  binders : List String
  applications : List String
  obligations : List String
  dependencies : List String
  deriving Repr, DecidableEq, ToExpr, ToJson, FromJson

structure File where
  version : Nat
  profile : Profile
  ordinals : List Nat
  deriving Repr, DecidableEq, ToExpr, ToJson, FromJson

def File.render (f : File) := (toJson f).compress ++ "\n"

def File.allowed (f : File) : Prop :=
  f.version = 1 ∧ f.ordinals.length ≤ 64 ∧ (∀ i ∈ f.ordinals, i < 256) ∧
  f.profile.subject ≠ "" ∧ f.profile.inputs ≠ "" ∧
  f.profile.source ≠ [] ∧ f.profile.binders ≠ [] ∧ f.profile.applications ≠ [] ∧
  f.profile.obligations ≠ [] ∧ f.profile.dependencies ≠ []

instance (f : File) : Decidable f.allowed := by unfold File.allowed; infer_instance

/-- Compare the complete canonical serialization, rejecting extra
    fields, duplicate keys, an obsolete format and trailing content. -/
def File.parse (bytes : String) : Except String File := do
  if bytes.utf8ByteSize > 65536 then throw "receipt size limit"
  let data ← Json.parse bytes
  let f : File ← fromJson? data
  unless f.render == bytes do throw "noncanonical receipt"
  unless f.allowed do throw "invalid receipt profile or instruction budget"
  return f

def File.propose (header : Profile) {p : Plan}
    (trace : p.Inputs) (answer : p.Answer) : Except String File := do
  let some choices := p.encode trace answer | throw "incomplete candidate"
  let f : File := ⟨1,header,choices⟩
  unless f.allowed && f.render.utf8ByteSize ≤ 65536 do throw "candidate exceeds profile"
  return f

/-- Read beside the source file. Only a project-authored literal
    basename ending in .json can be used. -/
elab "cpp_receipt% " name:str : term => do
  let file := name.getString
  unless file.endsWith ".json" && file.toList.all (fun c =>
      c.isAlphanum || c == '_' || c == '-' || c == '.') do
    throwErrorAt name "expected a receipt basename"
  let path : System.FilePath := ← getFileName
  let path := path.withFileName file
  let raw ← IO.FS.withFile path .read (fun h => h.read 65537)
  let some bytes := String.fromUTF8? raw | throwErrorAt name "invalid UTF-8"
  match File.parse bytes with
  | .error e => throwErrorAt name "invalid receipt {file}, {e}"
  | .ok f => return toExpr f

namespace Plan
variable {Δ : Type} {p : Plan} {law : Law Δ p} {v w : World Δ}
  {r : Receipt Δ p} {h : Profile} {f : File}

structure Accepted (h : Profile) (r : Receipt Δ p) (f : File) : Prop where
  limits : f.allowed
  profile : f.profile = h
  loaded : Loaded r f.ordinals

theorem Checked.exchange (old : Checked law v r) (now : Matches w r)
    (file : Accepted h r f) (facts : law.premise w.args) :
    p.readBack (p.capture w) f.ordinals = some (p.resolve w,[]) ∧
      p.resolve w = r.answer ∧ p.Complete r.answer ∧ law.result w.args r.answer :=
  old.reopen now file.loaded facts

end Plan
end Theseus.Framework.Revalidate

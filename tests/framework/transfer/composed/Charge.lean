import JoinedHeader
import ScalarProvider

/-! A single header proof for both clients. Every representable signed input
    is permitted, including the minimum integer. Only the parameter uses a slot. -/
namespace PublicCalls.Charge
open Theseus Theseus.Framework Theseus.Framework.Buffer.Scalar Theseus.Logic
open Theseus.Tests.JoinedHeader

def method := cpp_select% (select program_declarations (.free "charge")
  (some "int (int) noexcept"))

def left (n : Int) := max 0 (n-4)
def price (n : Int) : Result := ⟨left n,1,fun _ => []⟩

def input : Layout Int := layoutOf method fun _ _ x => [.int x]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem body {p : Program} (l : Header.Linked program p) :
    Buffer.Scalar.Contract p method.key input (fun _ n => Fits n)
      (fun _ => 1) (fun _ x => left x) := by
  apply Buffer.Scalar.implement (method.link l) rfl (by rfl)
  intro c n valid room
  unfold Fits at valid
  unfold left
  cpp_scalar_body
  cpp_scalar_if (n < 4)
  all_goals omega

theorem provider {p : Program} (l : Header.Linked program p) {n : Int} (ok : Fits n) :
    PublicCalls.Contract p method.key n (price n) :=
  scalarProvider (body l) ok rfl

#print axioms body
#print axioms provider
end PublicCalls.Charge

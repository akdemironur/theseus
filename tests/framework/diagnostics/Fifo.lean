import tests.framework.diagnostics.Site
import Theseus.Library.Concurrent.FifoArguments
import Theseus.Library.Concurrent.Program

/-! Resolve both argument orders at the protected pop in take. The
    output lvalue must designate this worker's own cell. -/
namespace Theseus.Tests.Diagnostics.Fifo
open Framework Logic Library Library.Concurrent Library.Concurrent.FIFO

def root := cpp_select% (definition program "_Z4takeR8IntQueueRi")
def site := DiagnosticSite.atExpr root [1,0]
def binding : DiagnosticSite.Bound root ``root [1,0] 7 site :=
  DiagnosticSite.bind root ``root [1,0] 7 rfl rfl

theorem selected : site = guardedCall Setup.parallel true := rfl

def caller := cpp_select% (definition program "_Z6secondR8IntQueueRi")
def initialCall := DiagnosticSite.atExpr caller [0,0]
def callerBinding : DiagnosticSite.Bound caller ``caller [0,0] 9 initialCall :=
  DiagnosticSite.bind caller ``caller [0,0] 9 rfl rfl

theorem callsTake : Stmt.eval initialCall = command Setup.parallel true 27 .pop ∧
    initialCall = .call initialCall.info root.key
      [workerQueue Setup.parallel true 27 .pop,workerArg Setup.parallel true 27 .pop] :=
  ⟨rfl,rfl⟩

def target (m : Memory) (t : Bool) : Prop :=
  Gathers program m site site.info Queue.popName
    [.ptr Setup.parallel.site.loc,.loc (Setup.parallel.out t)]

section
attribute [local cpp_vc_rule] gather2
#cpp_probe_vc site : ∀ (m : Memory) (t : Bool),
  Eval program (receiver Setup.parallel true) m (.ptr Setup.parallel.site.loc) m →
  target m t
end

section
#cpp_probe_vc site : ∀ (m : Memory) (t : Bool),
  Eval program (receiver Setup.parallel true) m (.ptr Setup.parallel.site.loc) m →
  Eval program (argument Setup.parallel true) m (.loc (Setup.parallel.out t)) m →
  target m t
end

section
attribute [local cpp_vc_rule] gather2
#cpp_probe_vc site : ∀ (m : Memory) (t : Bool),
  Eval program (receiver Setup.parallel true) m (.ptr Setup.parallel.site.loc) m →
  Eval program (argument Setup.parallel true) m (.loc (Setup.parallel.out t)) m →
  target m t

theorem repaired (m : Memory) (t : Bool)
    (self : Eval program (receiver Setup.parallel true) m (.ptr Setup.parallel.site.loc) m)
    (output : Eval program (argument Setup.parallel true) m (.loc (Setup.parallel.out t)) m) :
    target m t := by cpp_apply_vc
end

#print axioms repaired
end Theseus.Tests.Diagnostics.Fifo

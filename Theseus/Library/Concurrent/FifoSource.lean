import Theseus.Library.Concurrent.FifoModel

/-! Main binds one output reference to each worker. Both workers share
the same live queue. Main's size query follows their two joins. -/
namespace Theseus.Library.Concurrent.FIFO

def startStmt (cfg : Setup.Config) (t : Bool) :=
  let row := cfg.row - (if t then 3 else 4)
  let loc := cfg.d.loc row
  let ref := fun ty col id => Expr.var ⟨ty,.lvalue,loc col⟩ id
  Stmt.eval (.call ⟨.void,.prvalue,loc 3⟩
    (if t then "_Z12start_secondR8IntQueueRi" else "_Z11start_firstR8IntQueueRi")
    [ref Queue.ty (if t then 16 else 15) cfg.d.queue,
     ref .int (if t then 19 else 18) (if t then cfg.other else cfg.d.out)])

def joinStmt (cfg : Setup.Config) (t : Bool) :=
  let row := cfg.row - (if t then 1 else 2)
  Stmt.eval (.call ⟨.void,.prvalue,cfg.d.loc row 3⟩
    (if t then "_Z11join_secondv" else "_Z10join_firstv") [])

def source (cfg : Setup.Config) (ops : Bool → List Op) : Source Op Answer where
  toInterface := interface cfg
  pre := cfg.decls
  sync := [startStmt cfg false,startStmt cfg true,joinStmt cfg false,joinStmt cfg true]
  post := [.ret (some (cfg.d.result (.size cfg.row)))]
  scripts := ops
  initialOut := fun _ => 123

def parallel := source Setup.parallel parallelOps

end Theseus.Library.Concurrent.FIFO

/- Run after verification/Ranges.lean and all concrete framework proofs.
   Include private and opaque helpers and active rule registrations. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
run_meta do
  let some dest ← IO.getEnv "THESEUS_SURFACE_OUTPUT" | throwError "missing query output"
  let h ← IO.FS.Handle.mk dest .write
  IO.withStdout (.ofHandle h) do
    let env ← getEnv
    let mut roots := []
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if (`Theseus).isPrefixOf mod then
        let deps := data.imports.map (fun i => i.module.toString)
        IO.println <| Json.compress <| Json.arr #[toJson mod.toString, toJson deps]
        if (`Theseus.Applications).isPrefixOf mod || (`Theseus.Framework).isPrefixOf mod then
          for c in data.constants do
            roots := c.name :: roots
            if (`Theseus.Applications).isPrefixOf mod && Meta.isInstanceCore env c.name then
              IO.println <| Json.compress <| Json.arr
                #[toJson "registration",toJson "instance",toJson c.name.toString]
    let mut labels := []
    for (label,_) in (← labelExtensionMapRef.get).toList do
      if label.toString.startsWith "cpp_" then labels := label :: labels
    for label in labels do
      for n in ← labelled label do
        IO.println <| Json.compress <| Json.arr #[toJson "registration",toJson label.toString,toJson n.toString]
        roots := n :: roots
    measureDependencies roots
    h.flush

import Lean
open Lean
def kind (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .inductInfo _ => "ind"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .recInfo _ => "rec"
  | .ctorInfo _ => "ctor"
  | .quotInfo _ => "quot"
def projMod (n : Name) : Bool :=
  ![`Lean, `Init, `Std, `Lake].any (fun k => k.isPrefixOf n)
def inspectEnv (env : Environment) (tag : String) (targets : List Name) : IO Unit := do
  let mods := env.header.moduleNames
  let graph ← IO.FS.Handle.mk (tag ++ ".objects.tsv") .write
  let flagged ← IO.FS.Handle.mk (tag ++ ".flagged.tsv") .write
  let mut projects := 0
  let mut cnt := 0
  let mut thms := 0
  let mut ax := 0
  let mut uns := 0
  let mut part := 0
  let mut opq := 0
  for mod in mods, data in env.header.moduleData do
    if !projMod mod then continue
    projects := projects + 1
    unless data.constNames.size == data.constants.size do throw (IO.userError s!"bad length {mod}")
    graph.putStrLn (s!"{mod}\t{data.constants.size}\t" ++ String.intercalate " " (data.imports.toList.map fun i => i.module.toString))
    for n in data.constNames, ci in data.constants do
      unless n == ci.name do throw (IO.userError s!"bad name {mod}.{n}")
      cnt := cnt + 1
      if ci.isUnsafe then uns := uns + 1
      if ci.isPartial then part := part + 1
      let k := kind ci
      if k == "thm" then thms := thms + 1
      if k == "opaque" then opq := opq + 1
      if k == "axiom" then ax := ax + 1
      if k == "axiom" || k == "opaque" || ci.isUnsafe || ci.isPartial then
        flagged.putStrLn s!"{mod}\t{n}\t{k}\t{ci.isUnsafe}\t{ci.isPartial}"
  graph.flush
  flagged.flush
  IO.println s!"{tag} imported={mods.size} local={projects} entries={cnt} theorems={thms} axiom={ax} unsafe={uns} partial={part} opaque={opq}"
  (← IO.getStdout).flush
  if targets.isEmpty then return
  let reached ← IO.FS.Handle.mk (tag ++ ".reachable.tsv") .write
  let mut seen : Std.HashSet Name := {}
  let mut todo := targets.toArray
  let mut axs : NameSet := {}
  let mut rmods : NameSet := {}
  let mut bad := 0
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.toKernelEnv.find? n | throw (IO.userError s!"missing {n}")
    let some i := env.getModuleIdxFor? n | throw (IO.userError s!"non-import {n}")
    let mod := mods[i.toNat]!
    let k := kind ci
    if k == "axiom" then axs := axs.insert n
    if ci.isUnsafe || ci.isPartial then
      bad := bad + 1
      IO.println s!"REACH_WARNING {n} {mod} {k} unsafe={ci.isUnsafe} partial={ci.isPartial}"
    if projMod mod then
      rmods := rmods.insert mod
      reached.putStrLn s!"{mod}\t{n}\t{k}"
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := todo.push d
    if seen.size % 50000 == 0 then
      IO.println s!"seen {seen.size} pending {todo.size} at {n}"
      (← IO.getStdout).flush
      reached.flush
  reached.flush
  IO.println s!"{tag} reach={seen.size} reachedModules={rmods.toList.length} unsafeOrPartial={bad} rawAxioms={axs.toList}"
  unless bad == 0 && axs.toList.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do
    throw (IO.userError "dependency verification failed")
def main (args : List String) : IO Unit := do
  let root :: tag :: rest := args | throw (IO.userError "root label [theorem...]")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := root.toName}] {} 0
  inspectEnv env tag (rest.map String.toName)

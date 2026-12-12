import Lean.Elab.ParseImportsFast

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw (IO.userError "expected manifest")
  let files := (← IO.FS.lines manifest)
  for file in files do
    let content ← IO.FS.readFile file
    let head ← Lean.parseImports' content file
    let deps := (head.imports.map fun imp => imp.module.toString).toList
    IO.println (file ++ "\t" ++ String.intercalate " " deps)

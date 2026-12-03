import ForcedWindowCone

open PairLeaf180.AllEven

private def escapeLeanStr (s : String) : String :=
  let s1 := s.replace "\\" "\\\\"
  let s2 := s1.replace "\"" "\\\""
  let s3 := s2.replace "\r" "\\r"
  let s4 := s3.replace "\t" "\\t"
  let s5 := s4.replace "\n" "\\n"
  "\"" ++ s5 ++ "\""

private def fmtListNat (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def commonPrelude (ns : String) (recDepth : Nat) : String :=
  String.intercalate "\n" [
    s!"namespace {ns}",
    "open PairLeaf180.AllEven",
    "set_option maxHeartbeats 0",
    s!"set_option maxRecDepth {recDepth}",
    ""
  ]

private def blocksHelpers : String :=
  "private theorem blocksOK_append {t : SWTable} {s : Nat} {a b : List Nat}\n" ++
  "    (ha : t.BlocksOK s a) (hb : t.BlocksOK (s + a.sum) b) : t.BlocksOK s (a ++ b) := by\n" ++
  "  induction a generalizing s with\n" ++
  "  | nil => simpa using hb\n" ++
  "  | cons n ns ih => exact ⟨ha.1, ih ha.2 (by simpa [List.sum_cons, Nat.add_assoc] using hb)⟩\n\n" ++
  "private theorem blocksOK_join {t : SWTable} {s mid m n : Nat} {a b : List Nat}\n" ++
  "    (ha : t.BlocksOK s a) (hb : t.BlocksOK mid b)\n" ++
  "    (hs : s + m = mid) (hm : a.sum = m) (hn : b.sum = n) :\n" ++
  "    t.BlocksOK s (a ++ b) ∧ (a ++ b).sum = m + n := by\n" ++
  "  subst hs hm hn\n" ++
  "  exact ⟨blocksOK_append ha hb, List.sum_append⟩\n"

private abbrev JoinItem := String × String × String × Nat × Nat

private def emitJoinTree (tag : String) (items : Array JoinItem) (lo hi : Nat) :
    Array String × JoinItem :=
  if hi ≤ lo + 1 then
    (#[], items[lo]!)
  else
    let mid := (lo + hi) / 2
    let (lcode, ll, lp, lsum, ls, lm) := emitJoinTree tag items lo mid
    let (rcode, rl, rp, rsum, _, rn) := emitJoinTree tag items mid hi
    let lens := s!"lens_{tag}_{lo}_{hi}"
    let join := s!"join_{tag}_{lo}_{hi}"
    let code := lcode ++ rcode ++ #[
      s!"private def {lens} := {ll} ++ {rl}",
      s!"private theorem {join} : SWTable.BlocksOK win.file.table {ls} {lens} ∧ {lens}.sum = {lm+rn} :=",
      s!"  blocksOK_join {lp} {rp} (by decide) {lsum} {rsum}"]
    (code, lens, s!"{join}.1", s!"{join}.2", ls, lm+rn)
termination_by hi - lo
decreasing_by all_goals omega

private def emitShard (modName ns : String) (shardIdx recDepth first stop nl : Nat) :
    (String × Nat × Nat) := Id.run do
  let mut lines := #[s!"import Generated.SWTables.{modName}.Data",commonPrelude ns recDepth,blocksHelpers]
  let mut segInfos : Array (Nat × Nat × String) := #[]
  let mut row := first
  while row < stop do
    let width := min (stop-row) (if row<nl then min 4 (nl-row) else 16)
    let pname := s!"block_{row}"
    lines := lines.push s!"private theorem {pname} : SWTable.checkBlock win.file.table {row} {width} = true :="
    let proof := if row<nl then "PairLeaf180.ForcedWindowCone.block_checked (s := win.rows)"
      else s!"IndexedFile.block_checked (s := win.rows) {row} {width}"
    lines := lines.push s!"  {proof} (by decide +kernel)"
    segInfos := segInfos.push (row,width,pname)
    row := row+width
  let chunkSize := 16
  let mut chunkItems : Array (String × String × String × Nat × Nat) := #[]
  let mut ci := 0
  let mut pos := 0
  while pos < segInfos.size do
    let hi := min segInfos.size (pos + chunkSize)
    let grp := segInfos.extract pos hi
    let start0 := grp[0]!.1
    let lens := grp.toList.map (·.2.1)
    let tot := lens.foldl (· + ·) 0
    let mut pf := "True.intro"
    for idx in List.range grp.size do
      let pname := grp[grp.size - 1 - idx]!.2.2
      pf := s!"⟨{pname}, {pf}⟩"
    let lname := s!"lenChunk_{shardIdx}_{ci}"
    let oname := s!"okChunk_{shardIdx}_{ci}"
    let sname := s!"sumChunk_{shardIdx}_{ci}"
    lines := lines.push s!"private def {lname} : List Nat := {fmtListNat lens}"
    lines := lines.push s!"private theorem {oname} : SWTable.BlocksOK (TableFile.table win.file) {start0} {lname} := {pf}"
    lines := lines.push s!"private theorem {sname} : {lname}.sum = {tot} := by decide"
    chunkItems := chunkItems.push (lname, oname, sname, start0, tot)
    ci := ci + 1
    pos := hi

  let (joins,treeL,treeP,treeS,shardStart,shardSum) := emitJoinTree (toString shardIdx) chunkItems 0 chunkItems.size
  lines := lines ++ joins
  lines := lines.push s!"def lenShard_{shardIdx} : List Nat := {treeL}"
  lines := lines.push s!"theorem okShard_{shardIdx} : SWTable.BlocksOK (TableFile.table win.file) {shardStart} lenShard_{shardIdx} := {treeP}"
  lines := lines.push s!"theorem sumShard_{shardIdx} : lenShard_{shardIdx}.sum = {shardSum} := {treeS}"
  lines := lines.push s!"end {ns}"
  return (String.intercalate "\n" lines.toList ++ "\n", shardStart, shardSum)

private def writeChanged (path : System.FilePath) (src : String) : IO Unit := do
  if (← path.pathExists) then
    if (← IO.FS.readFile path) == src then return
  IO.FS.writeFile path src

def runSharded (tablePathStr outPkgDirStr modName : String) (numShards : Nat) : IO UInt32 := do
  let rawText ← IO.FS.readFile tablePathStr
  let raw ← IO.ofExcept (parseTable rawText)
  let nl := raw.leaves.size
  let count := nl + raw.nodes.size + raw.whites.size
  if count=0 then throw (IO.userError "empty table")
  let actual := min count (max 1 numShards)
  let recDepth := max 32000 (16*count+2048)
  let ns := s!"PairLeaf180.AllEven.Generated.SWTables.{modName}"
  let outDir : System.FilePath := outPkgDirStr
  IO.FS.createDirAll outDir
  let data := String.intercalate "\n" [
    "import ForcedWindowCone",commonPrelude ns recDepth,
    s!"forced_indexed_data win.rows from {escapeLeanStr rawText}",
    "noncomputable def win.file : TableFile := IndexedFile.file win.rows",
    s!"end {ns}",""]
  writeChanged (outDir / "Data.lean") data
  let mut shardItems : Array JoinItem := #[]
  let mut imports := #[s!"import Generated.SWTables.{modName}.Data"]
  let mut first := 0
  let weighted := count+7*nl
  for k in [:actual] do
    let target := weighted*(k+1)/actual
    let desired := if target<8*nl then target/8 else nl+(target-8*nl)
    let stop := min (count-(actual-k-1)) (max (first+1) desired)
    let (src, st, sm) := emitShard modName ns k recDepth first stop nl
    writeChanged (outDir / s!"B{k}.lean") src
    imports := imports.push s!"import Generated.SWTables.{modName}.B{k}"
    shardItems := shardItems.push (s!"lenShard_{k}",s!"okShard_{k}",s!"sumShard_{k}",st,sm)
    IO.println s!"shard {k} start {first} end {stop}"
    first := stop
  let (joins,allL,allP,allS,_,totalSum) := emitJoinTree "main" shardItems 0 shardItems.size
  let mainSrc := String.intercalate "\n" (imports.toList ++ [
    "",
    commonPrelude ns recDepth,
    blocksHelpers] ++ joins.toList ++ [
    s!"private def lengths : List Nat := {allL}",
    s!"private theorem lengths_ok : SWTable.BlocksOK (TableFile.table win.file) 0 lengths := {allP}",
    s!"private theorem lengths_sum : lengths.sum = {totalSum} := {allS}",
    "theorem win.checked : SWTable.check (TableFile.table win.file) = true :=",
    "  IndexedFile.checkOfBlocks (s := win.rows) lengths (by rw [lengths_sum]; decide +kernel) lengths_ok",
    "theorem win :",
    "    SW.WWin (RootRef.whiteTurn (TableFile.rootRef win.file)) (Rep.pos (TableFile.root win.file)) :=",
    "  TableFile.sound (f := win.file) (Bool.and_eq_true_iff.mpr",
    "    ⟨IndexedFile.root_checked (s := win.rows) (by decide +kernel), win.checked⟩)",
    s!"end {ns}",
    ""
  ])
  writeChanged (outDir / "Main.lean") mainSrc
  -- Remove obsolete shards from this package after publishing its new Main.
  for entry in (← outDir.readDir) do
    let name := entry.fileName
    if name.startsWith "B" && name.endsWith ".lean" then
      if let some i := ((name.drop 1).dropEnd 5).toString.toNat? then
        if i≥actual && name==s!"B{i}.lean" then
          let old ← IO.FS.readFile entry.path
          if old.startsWith s!"import Generated.SWTables.{modName}.Data\n" then IO.FS.removeFile entry.path
  IO.println s!"Generated sharded {modName}: rows={count}, shards={actual}, totalSum={totalSum}"
  return 0

def runBatch (items : List (String × String × String × Nat)) : IO Unit := do
  for (tbl, outDir, mod, shards) in items do
    let rc ← runSharded tbl outDir mod shards
    if rc != 0 then
      throw (IO.userError s!"runSharded failed for {mod} with rc={rc}")

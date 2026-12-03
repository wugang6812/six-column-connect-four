import SWTableChecker

open PairLeaf180.AllEven

private def sumCertBoards : Rep → LeafCert → Nat
  | _, .point _ => 1
  | p, .chart marks _ =>
    let dummy : TableFile := ⟨⟨#[], #[], #[]⟩, p, .black (.leaf 0) false⟩
    let idx : IndexedFile := ⟨1, 0, 0, .single ⟨p, .chart marks (.pool [])⟩, .empty, .empty, dummy.root, dummy.rootRef⟩
    (List.range (idx.sliceDepth 0)).foldl (fun acc j => acc * idx.sliceBase 0 j) 1
  | p, .fork _ _ l r => sumCertBoards p l + sumCertBoards p r

private def getSlicePlan (p : Rep) (cert : LeafCert) (limit : Nat) : Option (List Nat × Nat) :=
  match cert with
  | .chart _ _ =>
    let dummy : TableFile := ⟨⟨#[], #[], #[]⟩, p, .black (.leaf 0) false⟩
    let idx : IndexedFile := ⟨1, 0, 0, .single ⟨p, cert⟩, .empty, .empty, dummy.root, dummy.rootRef⟩
    let k := idx.sliceDepth 0
    let bases := (List.range k).map (idx.sliceBase 0)
    let size (d : Nat) := (bases.drop d).foldl (· * ·) 1
    if size 0 ≤ limit then none
    else some (bases, ((List.range (k + 1)).find? fun d => size d ≤ limit).getD k)
  | _ => none

private inductive ForkPlan where
  | direct (path : List Bool) (weight : Nat)
  | chartSliced (path : List Bool) (bases : List Nat) (depth : Nat) (weight : Nat)
  | branch (path : List Bool) (left right : ForkPlan) (weight : Nat)
  deriving Inhabited

private def ForkPlan.weight : ForkPlan → Nat
  | .direct _ w => w
  | .chartSliced _ _ _ w => w
  | .branch _ _ _ w => w

private def getForkPlan (p : Rep) (cert : LeafCert) (path : List Bool) (limit : Nat) : ForkPlan :=
  match cert with
  | .point _ => .direct path 1
  | .chart _ _ =>
    let dummy : TableFile := ⟨⟨#[], #[], #[]⟩, p, .black (.leaf 0) false⟩
    let idx : IndexedFile := ⟨1, 0, 0, .single ⟨p, cert⟩, .empty, .empty, dummy.root, dummy.rootRef⟩
    let k := idx.sliceDepth 0
    let bases := (List.range k).map (idx.sliceBase 0)
    let size (d : Nat) := (bases.drop d).foldl (· * ·) 1
    let tot := size 0
    if tot ≤ limit then .direct path (max 1 tot)
    else
      let d := ((List.range (k + 1)).find? fun d => size d ≤ limit).getD k
      .chartSliced path bases d (max 1 tot)
  | .fork _ _ l r =>
    let lp := getForkPlan p l (path ++ [false]) limit
    let rp := getForkPlan p r (path ++ [true]) limit
    .branch path lp rp (lp.weight + rp.weight)

private def slicePrefixes (bases : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
    (slicePrefixes bases n).flatMap fun p =>
      (List.range (bases.getD n 1)).map fun x => p ++ [x]

private inductive Seg where
  | block (start len weight : Nat)
  | sliced (row : Nat) (bases : List Nat) (depth : Nat) (weight : Nat)
  | forkSliced (row : Nat) (plan : ForkPlan) (weight : Nat)
  deriving Inhabited

private def Seg.len : Seg → Nat
  | .block _ l _ => l
  | .sliced .. => 1
  | .forkSliced .. => 1

private def Seg.start : Seg → Nat
  | .block s _ _ => s
  | .sliced r .. => r
  | .forkSliced r .. => r

private def Seg.weight : Seg → Nat
  | .block _ _ w => w
  | .sliced _ _ _ w => w
  | .forkSliced _ _ w => w

private def escapeLeanStr (s : String) : String :=
  let s1 := s.replace "\\" "\\\\"
  let s2 := s1.replace "\"" "\\\""
  let s3 := s2.replace "\r" "\\r"
  let s4 := s3.replace "\t" "\\t"
  let s5 := s4.replace "\n" "\\n"
  "\"" ++ s5 ++ "\""

private def packSegments (raw : RawTable) (f : TableFile) (width limit : Nat) : Array Seg := Id.run do
  let count := raw.leaves.size + raw.nodes.size + raw.whites.size
  let mut segs : Array Seg := #[]
  let mut start := 0
  let mut weight := 0
  for row in [:count + 1] do
    let leaf? := if h : row < f.table.leaves.size then some f.table.leaves[row] else none
    let sliced := leaf?.bind fun lr => getSlicePlan lr.rep lr.cert limit
    let forkPlan? := leaf?.bind fun lr =>
      match lr.cert with
      | .fork .. =>
        let fp := getForkPlan lr.rep lr.cert [] limit
        if fp.weight > limit then some fp else none
      | _ => none
    let isSpecial := sliced.isSome || forkPlan?.isSome
    let cost := match leaf? with
      | some lr => sumCertBoards lr.rep lr.cert
      | none => 1
    if row > start && (row == count || isSpecial || row - start ≥ width || weight + cost > limit) then
      segs := segs.push (.block start (row - start) (max 1 weight))
      start := row
      weight := 0
    if let some (bases, d) := sliced then
      segs := segs.push (.sliced row bases d (max 1 cost))
      start := row + 1
    else if let some fp := forkPlan? then
      segs := segs.push (.forkSliced row fp (max 1 fp.weight))
      start := row + 1
    else if row < count then
      weight := weight + cost
  return segs

private def partitionSegs (segs : Array Seg) (numShards : Nat) : Array (Array Seg) := Id.run do
  if segs.isEmpty then return #[]
  let actualShards := min numShards segs.size
  let totalWeight := segs.foldl (fun acc s => acc + s.weight) 0
  let target := max 1 ((totalWeight + actualShards - 1) / actualShards)
  let mut shards : Array (Array Seg) := #[]
  let mut cur : Array Seg := #[]
  let mut curW := 0
  for i in [:segs.size] do
    let s := segs[i]!
    let remIncludingCur := segs.size - i
    let remShardsIfFlushed := actualShards - shards.size - 1
    if !cur.isEmpty && remShardsIfFlushed > 0 && remIncludingCur ≥ remShardsIfFlushed &&
        (curW ≥ target || (s.weight ≥ target && curW + s.weight > target)) then
      shards := shards.push cur
      cur := #[]
      curW := 0
    cur := cur.push s
    curW := curW + s.weight
    let remSegs := segs.size - (i + 1)
    let remShardsNeeded := actualShards - shards.size - 1
    if remShardsNeeded > 0 && curW ≥ target && remSegs ≥ remShardsNeeded then
      shards := shards.push cur
      cur := #[]
      curW := 0
  if !cur.isEmpty then
    shards := shards.push cur
  return shards

private def fmtListNat (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def fmtBoolList (bs : List Bool) : String :=
  "[" ++ String.intercalate ", " (bs.map fun b => if b then "true" else "false") ++ "]"

private def pathTag (bs : List Bool) : String :=
  if bs.isEmpty then "root"
  else String.join (bs.map fun b => if b then "R" else "L")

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

private def emitForkLines (row : Nat) : ForkPlan → (Array String × String)
  | .direct path _ =>
    let pName := s!"sub_{row}_{pathTag path}"
    let lines := #[
      s!"private theorem {pName} : IndexedFile.rowSubCheck win.rows {row} {fmtBoolList path} = true := by decide +kernel"
    ]
    (lines, pName)
  | .chartSliced path bases d _ => Id.run do
    let pt := pathTag path
    let mkSliceName (pre : List Nat) : String :=
      s!"fslice_{row}_{pt}" ++ String.join (pre.map fun x => s!"_{x}")
    let mut lines : Array String := #[]
    for pre in slicePrefixes bases d do
      lines := lines.push s!"private theorem {mkSliceName pre} : IndexedFile.rowSubSlice win.rows {row} {fmtBoolList path} {fmtListNat pre} = true := by decide +kernel"
    for revLvl in List.range d do
      let lvl := d - 1 - revLvl
      let baseN := bases.getD lvl 1
      for pre in slicePrefixes bases lvl do
        let mut pf := "True.intro"
        for revX in List.range baseN do
          let x := baseN - 1 - revX
          pf := s!"(And.intro {mkSliceName (pre ++ [x])} {pf})"
        lines := lines.push s!"private theorem {mkSliceName pre} : IndexedFile.rowSubSlice win.rows {row} {fmtBoolList path} {fmtListNat pre} = true :="
        lines := lines.push s!"  IndexedFile.rowSubSlice_split {baseN} (by decide +kernel) (by decide +kernel) {pf}"
    let pName := s!"sub_{row}_{pt}"
    lines := lines.push s!"private theorem {pName} : IndexedFile.rowSubCheck win.rows {row} {fmtBoolList path} = true :="
    lines := lines.push s!"  IndexedFile.rowSubCheck_chart (by decide +kernel) {mkSliceName []}"
    return (lines, pName)
  | .branch path left right _ =>
    let (lLines, lName) := emitForkLines row left
    let (rLines, rName) := emitForkLines row right
    let pName := s!"sub_{row}_{pathTag path}"
    let lines := (lLines ++ rLines) ++ #[
      s!"private theorem {pName} : IndexedFile.rowSubCheck win.rows {row} {fmtBoolList path} = true :=",
      s!"  IndexedFile.rowSubCheck_fork (by decide +kernel) {lName} {rName}"
    ]
    (lines, pName)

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

/-- Select the representative proof after partitioning by the original box
weight. This keeps the row interval of each shard identical across replays. -/
private def replaySegments (f : TableFile) (plans : Array Seg) : Array Seg := Id.run do
  let mut out : Array Seg := #[]
  for seg in plans do
    let quick := (List.range' seg.start seg.len).all fun row =>
      match f.table.leaves[row]? with
      | some r => r.cert.windowPartner?.isSome
      | _ => false
    let next := if quick then Seg.block seg.start seg.len seg.len else seg
    match out.back?, next with
    | some (.block a n w), .block b m v =>
      if a+n == b && w+v ≤ 32 && b < f.table.leaves.size then
        out := out.pop.push (.block a (n+m) (w+v))
      else out := out.push next
    | _,_ => out := out.push next
  return out

private def emitShard (modName ns : String) (shardIdx recDepth : Nat) (segSlice : Array Seg) :
    (String × Nat × Nat) := Id.run do
  let mut lines : Array String := #[
    s!"import Generated.SWTables.{modName}.Data",
    commonPrelude ns recDepth,
    blocksHelpers
  ]
  let mut segInfos : Array (Nat × Nat × String) := #[]
  for s in segSlice do
    match s with
    | .block st ln _ =>
      let pname := s!"block_{st}"
      lines := lines.push s!"private theorem {pname} : SWTable.checkBlock (TableFile.table win.file) {st} {ln} = true :="
      lines := lines.push s!"  IndexedFile.block_checked (s := win.rows) {st} {ln} (by decide +kernel)"
      segInfos := segInfos.push (st, ln, pname)
    | .sliced row bases d _ =>
      let mkSliceName (pre : List Nat) : String :=
        s!"slice_{row}" ++ String.join (pre.map fun x => s!"_{x}")
      for pre in slicePrefixes bases d do
        lines := lines.push s!"private theorem {mkSliceName pre} : IndexedFile.rowSlice win.rows {row} {fmtListNat pre} = true := by decide +kernel"
      for revLvl in List.range d do
        let lvl := d - 1 - revLvl
        let baseN := bases.getD lvl 1
        for pre in slicePrefixes bases lvl do
          let mut pf := "True.intro"
          for revX in List.range baseN do
            let x := baseN - 1 - revX
            pf := s!"(And.intro {mkSliceName (pre ++ [x])} {pf})"
          lines := lines.push s!"private theorem {mkSliceName pre} : IndexedFile.rowSlice win.rows {row} {fmtListNat pre} = true :="
          lines := lines.push s!"  IndexedFile.rowSlice_split {baseN} (by decide +kernel) (by decide +kernel) {pf}"
      let pname := s!"block_{row}"
      lines := lines.push s!"private theorem {pname} : SWTable.checkBlock (TableFile.table win.file) {row} 1 = true :="
      lines := lines.push s!"  IndexedFile.sliced_block (by decide +kernel) {mkSliceName []}"
      segInfos := segInfos.push (row, 1, pname)
    | .forkSliced row plan _ =>
      let (fLines, rootName) := emitForkLines row plan
      lines := lines ++ fLines
      let pname := s!"block_{row}"
      lines := lines.push s!"private theorem {pname} : SWTable.checkBlock (TableFile.table win.file) {row} 1 = true :="
      lines := lines.push s!"  IndexedFile.fork_block (by decide +kernel) {rootName}"
      segInfos := segInfos.push (row, 1, pname)

  -- Group segments into chunks of 16 for O(1)-depth decide sums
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

def runSharded (tablePathStr outPkgDirStr modName : String) (numShards : Nat) : IO UInt32 := do
  let rawText ← IO.FS.readFile tablePathStr
  let raw ← match parseTable rawText with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"parseTable error: {e}"
      return 1
  let f ← match raw.prepare with
    | .ok tf => pure tf
    | .error e =>
      IO.eprintln s!"prepare error: {e}"
      return 1
  let count := raw.leaves.size + raw.nodes.size + raw.whites.size
  let recDepth := max 200000 (16 * count + 4096)
  let ns := s!"PairLeaf180.AllEven.Generated.SWTables.{modName}"
  let outDir : System.FilePath := outPkgDirStr
  IO.FS.createDirAll outDir

  -- Clean stale B*.lean files if regenerating with fewer shards
  for ent in (← outDir.readDir) do
    if ent.fileName.startsWith "B" && ent.fileName.endsWith ".lean" then
      IO.FS.removeFile ent.path

  -- Emit Data.lean
  let dataSrc := String.intercalate "\n" [
    "import SWTableChecker",
    commonPrelude ns recDepth,
    s!"noncomputable def win.rows : IndexedFile := sw_indexed_text% {escapeLeanStr rawText}",
    "noncomputable def win.file : TableFile := IndexedFile.file win.rows",
    s!"end {ns}",
    ""
  ]
  IO.FS.writeFile (outDir / "Data.lean") dataSrc

  let segs := packSegments raw f 8 32
  let shards := partitionSegs segs (max 1 numShards)
  let mut shardItems : Array (String × String × String × Nat × Nat) := #[]
  let mut imports : Array String := #[s!"import Generated.SWTables.{modName}.Data"]
  for k in [:shards.size] do
    let (src, st, sm) := emitShard modName ns k recDepth (replaySegments f shards[k]!)
    IO.FS.writeFile (outDir / s!"B{k}.lean") src
    imports := imports.push s!"import Generated.SWTables.{modName}.B{k}"
    shardItems := shardItems.push (s!"lenShard_{k}", s!"okShard_{k}", s!"sumShard_{k}", st, sm)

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
  IO.FS.writeFile (outDir / "Main.lean") mainSrc
  IO.println s!"Generated sharded {modName}: rows={count}, segs={segs.size}, shards={shards.size}, totalSum={totalSum}"
  return 0

def runBatch (items : List (String × String × String × Nat)) : IO Unit := do
  for (tbl, outDir, mod, shards) in items do
    let rc ← runSharded tbl outDir mod shards
    if rc != 0 then
      throw (IO.userError s!"runSharded failed for {mod} with rc={rc}")

import MidCutCheck

/-!
# Middle-cut transfer, part 12: reading certificate files (runtime check, Gate 3a type)

Text format (one item per line), produced by `theory/cert2lean.py` from the solver rows:
* `H <h>`, `J <J>`, `ROOT <index>`;
* `E <leaf> <w1..w6> <cut1..cut6> <reply1..reply6> <next1..next6>` with words over `B`/`W` (`.` = empty),
  cuts `-` or `r:XY` (lower and upper cell of the inserted pair), replies `-` / `F` (FREEZE) / `0..5`,
  next = index of the successor entry.

`checkFile` parses a file and evaluates `certB` and `rootB`.  By `cert_cone_win`, `certB k J = true`,
`rootB k.H root = true` and `root.leaf = false` imply that White wins the whole official cone of the root.
-/

namespace PairLeaf180.MidCut.Check

open SW

instance : Inhabited Entry := ⟨⟨fun _ => [], fun _ => none, false, fun _ => none, fun _ => 0⟩⟩

def colFun {α : Type} (l : List α) (d : α) : Col → α := fun c => l.getD c.val d

def parseWord (s : String) : Option (List Bool) :=
  if s = "." then some [] else
    s.toList.mapM fun ch => if ch = 'W' then some true else if ch = 'B' then some false else none

def parseCutTok (s : String) : Option (Option (Nat × Bool × Bool)) :=
  if s = "-" then some none else
  match s.splitOn ":" with
  | [r, p] =>
    match r.toNat?, p.toList with
    | some rv, [a, b] => some (some (rv, a = 'W', b = 'W'))
    | _, _ => none
  | _ => none

def parseReplyTok (s : String) : Option (Option Reply) :=
  if s = "-" then some none else
  if s = "F" then some (some .freeze) else
  match s.toNat? with
  | some n => if h : n < 6 then some (some (.move ⟨n, h⟩)) else none
  | none => none

def parseEntry (toks : List String) : Option Entry := do
  let leaf ← match toks.head? with | some "0" => some false | some "1" => some true | _ => none
  let rest := toks.drop 1
  if rest.length ≠ 24 then none
  let ws ← (rest.take 6).mapM parseWord
  let cs ← ((rest.drop 6).take 6).mapM parseCutTok
  let rs ← ((rest.drop 12).take 6).mapM parseReplyTok
  let ns ← ((rest.drop 18).take 6).mapM String.toNat?
  return ⟨colFun ws [], colFun cs none, leaf, colFun rs none, colFun ns 0⟩

structure CertFile where
  cert : Cert
  J : Nat
  root : Nat

def parseCertFile (s : String) : Option CertFile := do
  let lines := (s.splitOn "\n").filter (fun l => !l.isEmpty)
  let mut H := 0
  let mut J := 0
  let mut root := 0
  let mut es : Array Entry := #[]
  for l in lines do
    let toks := (l.splitOn " ").filter (fun t => !t.isEmpty)
    match toks with
    | ["H", v] => H ← v.toNat?
    | ["J", v] => J ← v.toNat?
    | ["ROOT", v] => root ← v.toNat?
    | "E" :: rest => es := es.push (← parseEntry rest)
    | _ => none
  return ⟨⟨H, es⟩, J, root⟩

/-- the verdict printed by `checkFile`; `WHOLE_CONE` is backed by `cert_cone_win` -/
def verdict (f : CertFile) : String :=
  let k := f.cert
  let r := k.entries[f.root]!
  let ok := decide (1 ≤ f.J) && decide (f.root < k.entries.size) && !r.leaf && certB k f.J && rootB k.H r
  s!"entries={k.entries.size} J={f.J} root={f.root} closedB={closedB k} certB={certB k f.J} rootB={rootB k.H r} => " ++
    (if ok then "WHOLE_CONE" else "REJECTED")

def checkFile (path : String) : IO Unit := do
  let s ← IO.FS.readFile path
  match parseCertFile s with
  | none => IO.println s!"{path}: PARSE_ERROR"
  | some f => IO.println s!"{path}: {verdict f}"

/-- first failing sub-check of the level conditions (diagnostics only) -/
def diagnose (f : CertFile) (lo : Nat := 0) : String := Id.run do
  let k := f.cert
  let mut out := ""
  let mut shown := 0
  for i in [0:k.entries.size] do
    let n := k.entries[i]!
    let Q := wordsPos k.H n.words
    let nb := noBlackB lo f.J Q n.cuts
    let ch := chainB f.J Q n.cuts
    let mut bad : List String := []
    if !nb then bad := bad ++ ["noBlack(state)"]
    if !ch then bad := bad ++ ["chain(state)"]
    for c in [0:6] do
      if hc : c < 6 then
        let col : Col := ⟨c, hc⟩
        if (n.words col).length < k.H then
          let w1 := push n.words col false
          let cs1 := afterMoveW k.H n.cuts w1 col
          if !noBlackB lo f.J (wordsPos k.H w1) cs1 then bad := bad ++ [s!"noBlack(after B{c})"]
          if !chainB f.J (wordsPos k.H w1) cs1 then bad := bad ++ [s!"chain(after B{c})"]
          match n.reply col with
          | some (.move e) =>
            let w2 := push w1 e true
            let cs2 := afterMoveW k.H cs1 w2 e
            if fourB (wordsPos k.H w2) true && !windowB (wordsPos k.H w2) cs2 then bad := bad ++ [s!"window(B{c} W{e.val})"]
          | _ => pure ()
    if !bad.isEmpty && shown < 8 then
      out := out ++ s!"entry {i}: {bad}\n"
      shown := shown + 1
  return out

def diagnoseFile (path : String) : IO Unit := do
  let s ← IO.FS.readFile path
  match parseCertFile s with
  | none => IO.println "PARSE_ERROR"
  | some f => IO.println (diagnose f)

/-- second version (PairLeaf leaves allowed); `WHOLE_CONE` is backed by `cert_cone_win2` -/
def verdict2 (f : CertFile) : String :=
  let k := f.cert
  let r := k.entries[f.root]!
  -- each sub-check is evaluated once (the earlier version evaluated `certB2` twice)
  let cb := closedB k
  let c2 := certB2 k f.J
  let rb := rootB k.H r
  let ok := decide (1 ≤ f.J) && decide (f.root < k.entries.size) && !r.leaf && c2 && rb
  let leaves := (k.entries.toList.filter (·.leaf)).length
  s!"entries={k.entries.size} leaves={leaves} J={f.J} root={f.root} closedB={cb} certB2={c2} rootB={rb} => " ++
    (if ok then "WHOLE_CONE" else "REJECTED")

def checkFile2 (path : String) : IO Unit := do
  let s ← IO.FS.readFile path
  match parseCertFile s with
  | none => IO.println s!"{path}: PARSE_ERROR"
  | some f => IO.println s!"{path}: {verdict2 f}"

/-- batch driver: one verdict line per certificate (with its wall time), appended to `out` and flushed after
    every file -/
def checkFilesTo (out : String) (paths : List String) : IO Unit := do
  for path in paths do
    let t0 ← IO.monoMsNow
    let s ← IO.FS.readFile path
    let line := match parseCertFile s with
      | none => s!"{path}: PARSE_ERROR"
      | some f => s!"{path}: {verdict2 f}"
    let h ← IO.FS.Handle.mk out .append
    h.putStr line
    let t1 ← IO.monoMsNow
    h.putStrLn s!" ms={t1 - t0}"
    h.flush

/-- batch driver reading its arguments from the environment: `CERTS` (space-separated paths), `OUT` (result file) -/
def checkEnv : IO Unit := do
  let out := (← IO.getEnv "OUT").getD "midcut_results.txt"
  let certs := ((← IO.getEnv "CERTS").getD "").splitOn " " |>.filter (!·.isEmpty)
  checkFilesTo out certs

/-- third version (FREEZE answers allowed): `f` is the lazy certificate, `f0` the fixed-height base certificate of the
    same root (`theory/base2lean.py`); `WHOLE_CONE` is backed by `cert_cone_win3` -/
def verdict3 (f f0 : CertFile) : String :=
  let k := f.cert
  let r := k.entries[f.root]!
  let k0 := f0.cert
  let r0 := k0.entries[f0.root]!
  let cb := closedB k
  let c3 := certB3 k f.J
  let rb := rootB k.H r
  let c0 := certB0 k0
  let sm := samePosB (wordsPos k0.H r0.words) (wordsPos k.H r.words)
  let ok := decide (1 ≤ f.J) && decide (f.root < k.entries.size) && !r.leaf && c3 && rb &&
    decide (f0.root < k0.entries.size) && !r0.leaf && c0 && sm
  let leaves := (k.entries.toList.filter (·.leaf)).length
  let fz := (k.entries.toList.filter fun n => !(allCols fun c => !decide (n.reply c = some .freeze))).length
  s!"entries={k.entries.size} leaves={leaves} freezeEntries={fz} J={f.J} root={f.root} closedB={cb} certB3={c3} rootB={rb} | base entries={k0.entries.size} certB0={c0} sameRoot={sm} => " ++
    (if ok then "WHOLE_CONE" else "REJECTED")

/-- check one (certificate, base certificate) pair; one line with its wall time appended to `out`, flushed -/
def checkPairTo (out path basePath : String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let s ← IO.FS.readFile path
  let s0 ← IO.FS.readFile basePath
  let line := match parseCertFile s, parseCertFile s0 with
    | some f, some f0 => s!"{path} + {basePath}: {verdict3 f f0}"
    | _, _ => s!"{path} + {basePath}: PARSE_ERROR"
  let h ← IO.FS.Handle.mk out .append
  h.putStr line
  let t1 ← IO.monoMsNow
  h.putStrLn s!" ms={t1 - t0}"
  h.flush

/-- batch driver for the third version: env `PAIRS` = space-separated `cert+base` pairs, `OUT` = result file -/
def checkEnv3 : IO Unit := do
  let out := (← IO.getEnv "OUT").getD "midcut_results3.txt"
  let pairs := ((← IO.getEnv "PAIRS").getD "").splitOn " " |>.filter (!·.isEmpty)
  for p in pairs do
    match p.splitOn "+" with
    | [a, b] => checkPairTo out a b
    | _ =>
      let h ← IO.FS.Handle.mk out .append
      h.putStrLn s!"{p}: BAD_PAIR"
      h.flush

/-- which leaf sub-check fails (diagnostics only) -/
def diagnoseLeaves (f : CertFile) : String := Id.run do
  let k := f.cert
  let mut out := ""
  let mut shown := 0
  for i in [0:k.entries.size] do
    let n := k.entries[i]!
    if n.leaf then
      let Q := wordsPos k.H n.words
      let mut bad : List String := []
      if !noBlackB 0 f.J Q n.cuts then bad := bad ++ ["noBlack"]
      if !chainB f.J Q n.cuts then bad := bad ++ ["chain"]
      for j in [0:f.J] do
        if !lowB (img j Q n.cuts zeroFill) then bad := bad ++ [s!"pairleaf(j={j})"]
      if !coneB (img f.J Q n.cuts zeroFill) then bad := bad ++ [s!"fullcone(J)"]
      if !zeroChainB f.J Q n.cuts then bad := bad ++ ["zeroChain"]
      if !evenParkB Q n.cuts then bad := bad ++ ["oddPark"]
      if !bad.isEmpty && shown < 8 then
        out := out ++ s!"leaf entry {i}: {bad}\n"
        shown := shown + 1
  return out

def diagnoseLeavesFile (path : String) : IO Unit := do
  let s ← IO.FS.readFile path
  match parseCertFile s with
  | none => IO.println "PARSE_ERROR"
  | some f => IO.println (diagnoseLeaves f)

end PairLeaf180.MidCut.Check

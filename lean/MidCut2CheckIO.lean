import MidCut2Check
import MidCutCheckIO

/-!
# Two-dimensional middle-cut transfer, part 8: certificate files and the runtime driver

Text format: the one-dimensional certificate lines (`H`, `J`, `ROOT`, `E …`) plus
`SA <cut1..cut6>` / `SB <cut1..cut6>` (static `a`- and `b`-cuts, `-` or `r:XY`) and `JA <n>` / `JB <n>` (box).
`WHOLE_CONE` is printed only when `cert2B` and `root2B` hold at a non-leaf root, i.e. it is backed by
`cert2_cone_win`.
-/

namespace PairLeaf180.MidCut2

open PairLeaf180 SW MidCut MidCut.Check

structure Cert2File where
  cert : Cert
  S : Static2
  Ja : Nat
  Jb : Nat
  root : Nat

def parseCert2File (s : String) : Option Cert2File := do
  let lines := (s.splitOn "\n").filter (fun l => !l.isEmpty)
  let mut H := 0
  let mut Ja := 0
  let mut Jb := 0
  let mut root := 0
  let mut sa : List Cut := List.replicate 6 none
  let mut sb : List Cut := List.replicate 6 none
  let mut es : Array Entry := #[]
  for l in lines do
    let toks := (l.splitOn " ").filter (fun t => !t.isEmpty)
    match toks with
    | ["H", v] => H ← v.toNat?
    | ["J", _] => pure ()
    | ["JA", v] => Ja ← v.toNat?
    | ["JB", v] => Jb ← v.toNat?
    | ["ROOT", v] => root ← v.toNat?
    | "SA" :: rest => sa ← rest.mapM parseCutTok
    | "SB" :: rest => sb ← rest.mapM parseCutTok
    | "E" :: rest => es := es.push (← parseEntry rest)
    | _ => none
  return ⟨⟨H, es⟩, ⟨colFun sa none, colFun sb none⟩, Ja, Jb, root⟩

def verdict2D (f : Cert2File) : String :=
  let k := f.cert
  let r := k.entries[f.root]!
  let cb := cert2B k f.S f.Ja f.Jb
  let rb := root2B k.H f.S r
  let ok := decide (f.root < k.entries.size) && !r.leaf && cb && rb
  let leaves := (k.entries.toList.filter (·.leaf)).length
  s!"entries={k.entries.size} leaves={leaves} Ja={f.Ja} Jb={f.Jb} root={f.root} cert2B={cb} root2B={rb} => " ++
    (if ok then "WHOLE_CONE" else "REJECTED")

/-- first failing entry and the failing part (diagnostics only) -/
def diagnose2D (f : Cert2File) : String := Id.run do
  let k := f.cert
  let S := f.S
  if !closedB k then return "closedB=false"
  let mut i := 0
  for n in k.entries do
    if !entry2B k S f.Ja f.Jb n then
      let Q := wordsPos k.H n.words
      let w := wf2B S Q n.cuts
      let c := chain2B S Q n.cuts true f.Ja f.Jb
      let b := noBlackBoxB S Q n.cuts f.Ja f.Jb
      let lz := if n.leaf then chain2B S Q n.cuts false f.Ja f.Jb else true
      let lb := if n.leaf then leafBoxB S Q n.cuts f.Ja f.Jb else true
      let ev := if n.leaf then evenParkedB Q n.cuts else true
      return s!"entry {i} leaf={n.leaf} wf2B={w} chainFull={c} noBlackBox={b} chainZero={lz} leafBox={lb} even={ev}"
    i := i + 1
  return "all entries pass"

def check2FilesTo (out : String) (paths : List String) : IO Unit := do
  for path in paths do
    let t0 ← IO.monoMsNow
    let s ← IO.FS.readFile path
    let line := match parseCert2File s with
      | none => s!"{path}: PARSE_ERROR"
      | some f =>
        let v := verdict2D f
        if v.endsWith "WHOLE_CONE" then s!"{path}: {v}" else s!"{path}: {v} [{diagnose2D f}]"
    let h ← IO.FS.Handle.mk out .append
    h.putStr line
    let t1 ← IO.monoMsNow
    h.putStrLn s!" ms={t1 - t0}"
    h.flush

/-- batch driver: `CERTS` (space-separated paths), `OUT` (result file) -/
def check2Env : IO Unit := do
  let out := (← IO.getEnv "OUT").getD "midcut2d_results.txt"
  let certs := ((← IO.getEnv "CERTS").getD "").splitOn " " |>.filter (!·.isEmpty)
  check2FilesTo out certs

end PairLeaf180.MidCut2

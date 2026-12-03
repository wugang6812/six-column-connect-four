/-
  CounterexampleQ20.lean
  Lean 4 (v4.34.0-rc2) kernel verification of the P20 -> Q20 counterexample (H = 24 -> H = 26)
  refuting Claude's unconditional distance-to-ceiling PairLeaf preservation conjecture.
  Matches `checkMatching192`, `pairLeaf192`, `stretchOptions`, and `admissibleCuts`
  from `a4air_colclosure_v18.cpp` bit-for-bit.
  Uses structural recursion and kernel evaluation with `by decide`.
-/

namespace PairLeaf180

inductive Player where
  | B
  | W
  deriving Repr, DecidableEq

structure Pos6 where
  h : Nat
  col : Fin 6 → List Player

def parseCol (s : String) : List Player :=
  s.toList.map fun ch => if ch == 'B' then Player.B else Player.W

def mkPos6 (h : Nat) (c0 c1 c2 c3 c4 c5 : String) : Pos6 :=
  { h := h
    col := fun i =>
      match i.val with
      | 0 => parseCol c0
      | 1 => parseCol c1
      | 2 => parseCol c2
      | 3 => parseCol c3
      | 4 => parseCol c4
      | _ => parseCol c5 }

structure Bits6 where
  c0 : Nat := 0
  c1 : Nat := 0
  c2 : Nat := 0
  c3 : Nat := 0
  c4 : Nat := 0
  c5 : Nat := 0
  deriving Repr, DecidableEq

def Bits6.get (b : Bits6) (i : Nat) : Nat :=
  match i with
  | 0 => b.c0
  | 1 => b.c1
  | 2 => b.c2
  | 3 => b.c3
  | 4 => b.c4
  | _ => b.c5

def Bits6.setCol (b : Bits6) (i v : Nat) : Bits6 :=
  match i with
  | 0 => { b with c0 := v }
  | 1 => { b with c1 := v }
  | 2 => { b with c2 := v }
  | 3 => { b with c3 := v }
  | 4 => { b with c4 := v }
  | _ => { b with c5 := v }

def Bits6.setBit (b : Bits6) (c y : Nat) : Bits6 :=
  b.setCol c ((b.get c) ||| (1 <<< y))

def Bits6.orCol (b : Bits6) (c mask : Nat) : Bits6 :=
  b.setCol c ((b.get c) ||| mask)

@[inline] def lowMask (n : Nat) : Nat :=
  (1 <<< n) - 1

def alternatingMask (startParity H : Nat) : Nat :=
  (List.range H).foldl
    (fun acc y => if y % 2 == startParity % 2 then acc ||| (1 <<< y) else acc)
    0

def hasFourSpan (a b d e : Nat) : Bool :=
  ((a &&& b &&& d &&& e) != 0) ||
  ((a &&& (b >>> 1) &&& (d >>> 2) &&& (e >>> 3)) != 0) ||
  (((a >>> 3) &&& (b >>> 2) &&& (d >>> 1) &&& e) != 0)

def hasFourCol (x : Nat) : Bool :=
  (x &&& (x >>> 1) &&& (x >>> 2) &&& (x >>> 3)) != 0

def hasFourMask (m : Bits6) : Bool :=
  hasFourCol m.c0 || hasFourCol m.c1 || hasFourCol m.c2 ||
  hasFourCol m.c3 || hasFourCol m.c4 || hasFourCol m.c5 ||
  hasFourSpan m.c0 m.c1 m.c2 m.c3 ||
  hasFourSpan m.c1 m.c2 m.c3 m.c4 ||
  hasFourSpan m.c2 m.c3 m.c4 m.c5

def colToBMask (ps : List Player) : Nat :=
  let rec go (xs : List Player) (idx acc : Nat) : Nat :=
    match xs with
    | [] => acc
    | Player.B :: rest => go rest (idx + 1) (acc ||| (1 <<< idx))
    | Player.W :: rest => go rest (idx + 1) acc
  go ps 0 0

def posToBMask (p : Pos6) : Bits6 :=
  { c0 := colToBMask (p.col 0)
    c1 := colToBMask (p.col 1)
    c2 := colToBMask (p.col 2)
    c3 := colToBMask (p.col 3)
    c4 := colToBMask (p.col 4)
    c5 := colToBMask (p.col 5) }

def posToLens (p : Pos6) : Bits6 :=
  { c0 := (p.col 0).length
    c1 := (p.col 1).length
    c2 := (p.col 2).length
    c3 := (p.col 3).length
    c4 := (p.col 4).length
    c5 := (p.col 5).length }

def isLive (p : Pos6) : Bool :=
  if p.h % 2 != 0 then false
  else
    let lens := posToLens p
    let lengthsOK :=
      lens.c0 ≤ p.h && lens.c1 ≤ p.h && lens.c2 ≤ p.h &&
      lens.c3 ≤ p.h && lens.c4 ≤ p.h && lens.c5 ≤ p.h
    if !lengthsOK then false
    else
      let bw := posToBMask p
      let w : Bits6 :=
        { c0 := (lowMask lens.c0) ^^^ (bw.c0 &&& lowMask lens.c0)
          c1 := (lowMask lens.c1) ^^^ (bw.c1 &&& lowMask lens.c1)
          c2 := (lowMask lens.c2) ^^^ (bw.c2 &&& lowMask lens.c2)
          c3 := (lowMask lens.c3) ^^^ (bw.c3 &&& lowMask lens.c3)
          c4 := (lowMask lens.c4) ^^^ (bw.c4 &&& lowMask lens.c4)
          c5 := (lowMask lens.c5) ^^^ (bw.c5 &&& lowMask lens.c5) }
      let b : Bits6 :=
        { c0 := bw.c0 &&& lowMask lens.c0
          c1 := bw.c1 &&& lowMask lens.c1
          c2 := bw.c2 &&& lowMask lens.c2
          c3 := bw.c3 &&& lowMask lens.c3
          c4 := bw.c4 &&& lowMask lens.c4
          c5 := bw.c5 &&& lowMask lens.c5 }
      !hasFourMask b && !hasFourMask w

abbrev CrossMatch := List (Nat × Nat)

def enumMatchingsAux (fuel : Nat) (xs : List Nat) : List CrossMatch :=
  match fuel, xs with
  | _, [] => [[]]
  | 0, _ => []
  | f + 1, a :: rest =>
    (List.range rest.length).flatMap fun idx =>
      match rest[idx]? with
      | none => []
      | some b =>
        let rem := rest.eraseIdx idx
        (enumMatchingsAux f rem).map fun m => (a, b) :: m

def enumMatchings (xs : List Nat) : List CrossMatch :=
  enumMatchingsAux 6 xs

def checkWindow
    (lens : Bits6) (W upperVert : Bits6)
    (cross : List (Nat × Nat))
    (lc0 lc1 lc2 lc3 ly0 ly1 ly2 ly3 : Nat) : Bool :=
  let getLC (k : Nat) : Nat := match k with | 0 => lc0 | 1 => lc1 | 2 => lc2 | _ => lc3
  let getLY (k : Nat) : Nat := match k with | 0 => ly0 | 1 => ly1 | 2 => ly2 | _ => ly3
  let stepCollect := (List.range 4).foldl
    (fun (st : Option (List Nat × List (Nat × Nat))) k =>
      match st with
      | none => none
      | some (partialIdx, req) =>
        let c := getLC k
        let y := getLY k
        let n := lens.get c
        if y < n then some (partialIdx, req)
        else if y == n && n % 2 == 1 then
          match cross.findIdx? (fun p => p.1 == c || p.2 == c) with
          | none => none
          | some g =>
            let side := match cross[g]? with | some (u, _) => if c == u then 0 else 1 | none => 0
            if req.any (fun rs => rs.1 == g) then none
            else some (partialIdx ++ [k], (g, side) :: req)
        else
          some (partialIdx ++ [k], req))
    (some ([], []))
  match stepCollect with
  | none => true
  | some (partialIdx, req) =>
    if partialIdx.isEmpty then false
    else
      partialIdx.all fun last =>
        let lcLast := getLC last
        let lyLast := getLY last
        let grav := partialIdx.all fun k =>
          k == last || !(getLC k == lcLast && getLY k > lyLast)
        if !grav then true
        else
          let (Wt, crossEarlier) := partialIdx.foldl
            (fun (acc : Bits6 × List Nat) k =>
              let c := getLC k
              let y := getLY k
              let n := lens.get c
              let acc1 :=
                if k != last then
                  if y == n && n % 2 == 1 then
                    match cross.findIdx? (fun p => p.1 == c || p.2 == c) with
                    | some g => (acc.1, if acc.2.contains g then acc.2 else g :: acc.2)
                    | none => acc
                  else
                    (acc.1.setBit c (y + 1), acc.2)
                else acc
              if y > n then
                let ce2 :=
                  if n % 2 == 1 then
                    match cross.findIdx? (fun p => p.1 == c || p.2 == c) with
                    | some g => if acc1.2.contains g then acc1.2 else g :: acc1.2
                    | none => acc1.2
                  else acc1.2
                let wt2 := acc1.1.orCol c ((upperVert.get c) &&& lowMask y)
                (wt2, ce2)
              else acc1)
            (W, [])
          let (WtFixed, unk) := crossEarlier.foldl
            (fun (acc : Bits6 × List Nat) g =>
              match cross[g]? with
              | none => acc
              | some (u, v) =>
                match req.find? (fun rs => rs.1 == g) with
                | some (_, 0) => (acc.1.setBit v (lens.get v), acc.2)
                | some (_, _) => (acc.1.setBit u (lens.get u), acc.2)
                | none => (acc.1, g :: acc.2))
            (Wt, [])
          let nUnk := unk.length
          (List.range (1 <<< nUnk)).all fun mask =>
            let Wtest := (List.range nUnk).foldl
              (fun Wcur idx =>
                match unk[idx]? with
                | none => Wcur
                | some g =>
                  match cross[g]? with
                  | none => Wcur
                  | some (u, v) =>
                    if ((mask >>> idx) &&& 1) == 1 then Wcur.setBit u (lens.get u)
                    else Wcur.setBit v (lens.get v))
              WtFixed
            hasFourMask Wtest

def scanMask
    (H : Nat) (lens : Bits6) (W upperVert : Bits6)
    (cross : List (Nat × Nat))
    (baseC dc dy m : Nat) (downRight : Bool) : Bool :=
  (List.range H).all fun y =>
    if ((m >>> y) &&& 1) == 0 then true
    else if downRight then
      checkWindow lens W upperVert cross baseC (baseC + 1) (baseC + 2) (baseC + 3) (y + 3) (y + 2) (y + 1) y
    else
      checkWindow lens W upperVert cross baseC (baseC + dc) (baseC + 2 * dc) (baseC + 3 * dc) y (y + dy) (y + 2 * dy) (y + 3 * dy)

def checkMatching (bw lens : Bits6) (H : Nat) (cross : CrossMatch) : Bool :=
  if H % 2 != 0 then false
  else
    let crossValid := cross.all fun (a, b) =>
      a < 6 && b < 6 && a != b &&
      lens.get a < H && lens.get a % 2 == 1 &&
      lens.get b < H && lens.get b % 2 == 1
    if !crossValid then false
    else
      let unpartneredOdd := (List.range 6).any fun c =>
        let n := lens.get c
        n < H && n % 2 == 1 && !(cross.any fun p => p.1 == c || p.2 == c)
      if unpartneredOdd then false
      else
        let maskH := lowMask H
        let even0 := alternatingMask 0 H
        let odd0  := alternatingMask 1 H
        let initCol (c : Nat) : Nat × Nat × Nat × Nat :=
          let n := lens.get c
          let lowN := lowMask n
          let b := (bw.get c) &&& lowN
          let w := lowN ^^^ b
          if n < H then
            let start := n + (n % 2)
            let aboveStart := maskH ^^^ lowMask start
            let lowV := aboveStart &&& even0
            let uv := aboveStart &&& odd0
            let cb0 := b ||| lowV
            let cb := if n % 2 == 1 then cb0 ||| (1 <<< n) else cb0
            (b, w, uv, cb)
          else (b, w, 0, b)
        let r0 := initCol 0; let r1 := initCol 1; let r2 := initCol 2
        let r3 := initCol 3; let r4 := initCol 4; let r5 := initCol 5
        let W : Bits6 := ⟨r0.2.1, r1.2.1, r2.2.1, r3.2.1, r4.2.1, r5.2.1⟩
        let upperVert : Bits6 := ⟨r0.2.2.1, r1.2.2.1, r2.2.2.1, r3.2.2.1, r4.2.2.1, r5.2.2.1⟩
        let candB : Bits6 := ⟨r0.2.2.2, r1.2.2.2, r2.2.2.2, r3.2.2.2, r4.2.2.2, r5.2.2.2⟩
        let Wfull : Bits6 :=
          ⟨W.c0 ||| upperVert.c0, W.c1 ||| upperVert.c1, W.c2 ||| upperVert.c2,
           W.c3 ||| upperVert.c3, W.c4 ||| upperVert.c4, W.c5 ||| upperVert.c5⟩
        let nCross := cross.length
        let fullOK := (List.range (1 <<< nCross)).all fun mask =>
          let Wf := (List.range nCross).foldl
            (fun Wcur g =>
              match cross[g]? with
              | none => Wcur
              | some (u, v) =>
                if ((mask >>> g) &&& 1) == 1 then Wcur.setBit u (lens.get u)
                else Wcur.setBit v (lens.get v))
            Wfull
          hasFourMask Wf
        if !fullOK then false
        else
          let vertOK := (List.range 6).all fun c =>
            let bc := candB.get c
            let mv := bc &&& (bc >>> 1) &&& (bc >>> 2) &&& (bc >>> 3)
            mv == 0 || scanMask H lens W upperVert cross c 0 1 mv false
          if !vertOK then false
          else
            (List.range 3).all fun c =>
              let a := candB.get c
              let b := candB.get (c + 1)
              let d := candB.get (c + 2)
              let e := candB.get (c + 3)
              let mh  := a &&& b &&& d &&& e
              let mdu := a &&& (b >>> 1) &&& (d >>> 2) &&& (e >>> 3)
              let mdd := (a >>> 3) &&& (b >>> 2) &&& (d >>> 1) &&& e
              (mh == 0 || scanMask H lens W upperVert cross c 1 0 mh false) &&
              (mdu == 0 || scanMask H lens W upperVert cross c 1 1 mdu false) &&
              (mdd == 0 || scanMask H lens W upperVert cross c 0 0 mdd true)

def pairLeafB (p : Pos6) : Bool :=
  if p.h % 2 != 0 then false
  else
    let bw := posToBMask p
    let lens := posToLens p
    let odd := (List.range 6).filter fun c => lens.get c < p.h && lens.get c % 2 == 1
    if odd.length % 2 != 0 then false
    else
      (enumMatchings odd).any fun m => checkMatching bw lens p.h m

-- Column-wise cuts matching `cval`, `cper`, `sepOK`, `stretchOptions`, `admissibleCuts`
inductive CellVal where
  | floor
  | black
  | white
  | air
  deriving Repr, DecidableEq

def cval (s : List Player) (y : Int) : CellVal :=
  if y ≤ 0 then CellVal.floor
  else
    let idx := (y - 1).toNat
    match s[idx]? with
    | some Player.B => CellVal.black
    | some Player.W => CellVal.white
    | none => CellVal.air

def cper (s : List Player) (y : Int) : Bool :=
  cval s y == cval s (y - 2)

def sepOK (La Ub d : Nat) : Bool :=
  let need := if d == 0 then 4 else d + 1
  Ub ≥ La + need

structure SOpt where
  st : List Player
  l : Nat
  u : Nat
  deriving DecidableEq

def listInsertPairAt (s : List Player) (p : Nat) : List Player :=
  match s[p]?, s[p - 1]? with
  | some a, some b => s.take p ++ [a, b] ++ s.drop p
  | _, _ => s

def findUFrom (s : List Player) (h start : Nat) : Nat :=
  let ys := (List.range (h + 3 - start)).map (· + start)
  match ys.find? (fun y => !(y ≤ h && cper s (Int.ofNat y))) with
  | some y => y
  | none => h + 3

def stretchOptions (s : List Player) (h : Nat) : List SOpt :=
  let n := s.length
  let stoneOpts : List SOpt :=
    if n < 2 then []
    else
      (List.range (n - 1)).map fun k =>
        let p := k + 1
        let st := listInsertPairAt s p
        let L := ((List.range (p + 1)).map (· + 1)).foldl
          (fun acc y => if !cper s (Int.ofNat y) then y else acc) 0
        let U := findUFrom s h (p + 2)
        { st := st, l := L, u := U }
  let airOpt : List SOpt :=
    if n + 1 ≤ h then
      let L := ((List.range (n + 2)).map (· + 1)).foldl
        (fun acc y => if !cper s (Int.ofNat y) then y else acc) 0
      [{ st := s, l := L, u := h + 1 }]
    else []
  stoneOpts ++ airOpt

def isAdmissibleStretch (p q : Pos6) : Bool :=
  if q.h != p.h + 2 then false
  else
    let opts : Fin 6 → List SOpt := fun c =>
      (stretchOptions (p.col c) p.h).filter fun o => o.st == q.col c && sepOK o.l o.u 0
    (opts 0).any fun o0 =>
    (opts 1).any fun o1 =>
      sepOK o1.l o0.u 1 && sepOK o0.l o1.u 1 &&
    (opts 2).any fun o2 =>
      sepOK o2.l o0.u 2 && sepOK o0.l o2.u 2 &&
      sepOK o2.l o1.u 1 && sepOK o1.l o2.u 1 &&
    (opts 3).any fun o3 =>
      sepOK o3.l o0.u 3 && sepOK o0.l o3.u 3 &&
      sepOK o3.l o1.u 2 && sepOK o1.l o3.u 2 &&
      sepOK o3.l o2.u 1 && sepOK o2.l o3.u 1 &&
    (opts 4).any fun o4 =>
      sepOK o4.l o1.u 3 && sepOK o1.l o4.u 3 &&
      sepOK o4.l o2.u 2 && sepOK o2.l o4.u 2 &&
      sepOK o4.l o3.u 1 && sepOK o3.l o4.u 1 &&
    (opts 5).any fun o5 =>
      sepOK o5.l o2.u 3 && sepOK o2.l o5.u 3 &&
      sepOK o5.l o3.u 2 && sepOK o3.l o5.u 2 &&
      sepOK o5.l o4.u 1 && sepOK o4.l o5.u 1

-- Explicit 16-move Black refutation replay on Q20 against White's vertical pairing
def q20Moves0Based : List Nat :=
  [0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 1]

def replayBlackWinsQ20 (p : Pos6) : Bool :=
  let bw := posToBMask p
  let lens := posToLens p
  let evenAll := (List.range 6).all fun c => lens.get c % 2 == 0
  if !evenAll || p.h % 2 != 0 then false
  else
    let w0 : Bits6 :=
      { c0 := (lowMask lens.c0) ^^^ (bw.c0 &&& lowMask lens.c0)
        c1 := (lowMask lens.c1) ^^^ (bw.c1 &&& lowMask lens.c1)
        c2 := (lowMask lens.c2) ^^^ (bw.c2 &&& lowMask lens.c2)
        c3 := (lowMask lens.c3) ^^^ (bw.c3 &&& lowMask lens.c3)
        c4 := (lowMask lens.c4) ^^^ (bw.c4 &&& lowMask lens.c4)
        c5 := (lowMask lens.c5) ^^^ (bw.c5 &&& lowMask lens.c5) }
    let b0 : Bits6 :=
      { c0 := bw.c0 &&& lowMask lens.c0
        c1 := bw.c1 &&& lowMask lens.c1
        c2 := bw.c2 &&& lowMask lens.c2
        c3 := bw.c3 &&& lowMask lens.c3
        c4 := bw.c4 &&& lowMask lens.c4
        c5 := bw.c5 &&& lowMask lens.c5 }
    let rec step (ms : List Nat) (b w lns : Bits6) : Bool :=
      match ms with
      | [] => false
      | [c] =>
        let r := lns.get c
        if r ≥ p.h then false
        else
          let b1 := b.setBit c r
          hasFourMask b1
      | c :: rest =>
        let r := lns.get c
        if r + 1 ≥ p.h then false
        else
          let b1 := b.setBit c r
          if hasFourMask b1 then false
          else
            let w1 := w.setBit c (r + 1)
            if hasFourMask w1 then false
            else step rest b1 w1 (lns.setCol c (r + 2))
    step q20Moves0Based b0 w0 lens

-- Counterexample base P20 (H=24) and 1-step stretch Q20 (H=26)
def P20 : Pos6 :=
  mkPos6 24
    "WBWBWBWBWBWB"
    "WBWB"
    "BWBW"
    "BWBW"
    "WBWBWBWBWBWWBBBW"
    "WBWBWBWB"

def Q20 : Pos6 :=
  mkPos6 26
    "WBWBWBWBWBWB"
    "WBWB"
    "BWBW"
    "BWBW"
    "WBWBWBWBWBWBWWBBBW"
    "WBWBWBWB"

theorem p20_live : isLive P20 = true := by decide

theorem p20_is_pairleaf : pairLeafB P20 = true := by decide

theorem q20_live : isLive Q20 = true := by decide

theorem q20_is_admissible_stretch : isAdmissibleStretch P20 Q20 = true := by decide

theorem q20_not_pairleaf : pairLeafB Q20 = false := by decide

theorem q20_black_16_move_win : replayBlackWinsQ20 Q20 = true := by decide

theorem q20_refutes_unconditional_pairleaf :
    isLive P20 = true ∧
    pairLeafB P20 = true ∧
    isAdmissibleStretch P20 Q20 = true ∧
    isLive Q20 = true ∧
    pairLeafB Q20 = false :=
  ⟨p20_live, p20_is_pairleaf, q20_is_admissible_stretch, q20_live, q20_not_pairleaf⟩

end PairLeaf180

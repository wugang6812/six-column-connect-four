#!/usr/bin/env python3
"""
Sharded Lean 4 PureAir certificate generator for op34_upB8 and proved_pureair_roots.txt:
- Ceiling shards (IndexedLiftCert.checkCeilingBlock + decide_lift_block 4)
- TallCol shards (IndexedLiftCert.checkTallColBlock + decide_lift_block 4)
- FinitePL modules (FiniteCertChecker.finiteCertOK)
Does NOT execute heavy Lean compilation on import/write — exposes emit_all() and compile helpers.
"""
import gzip
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
LEAN_ROOT = BASE / "lean"

LINES = []
for _c in range(6):
    LINES.append([(_c, 0), (_c, 1), (_c, 2), (_c, 3)])
for _c in range(3):
    LINES.append([(_c, 0), (_c + 1, 0), (_c + 2, 0), (_c + 3, 0)])
    LINES.append([(_c, 0), (_c + 1, 1), (_c + 2, 2), (_c + 3, 3)])
    LINES.append([(_c, 3), (_c + 1, 2), (_c + 2, 1), (_c + 3, 0)])


def windows(H):
    out = []
    for r in range(H):
        for ln in LINES:
            cells = [(c, r + dy) for (c, dy) in ln]
            if all(cells[i][1] < H for i in range(4)):
                out.append(cells)
    return out


def word_bits(col_str):
    v = 1
    for ch in reversed(col_str):
        v = 2 * v + (1 if ch == "W" else 0)
    return v


def ceiling_key(K, cols):
    radix = 1 << (K + 1)
    acc = 0
    for c in range(5, -1, -1):
        acc = acc * radix + word_bits(cols[c])
    return acc


def matchings_for(odd_cols):
    if not odd_cols:
        return [list(range(6))]
    res = []
    a = odd_cols[0]
    rest = odd_cols[1:]
    for b in rest:
        rem = [x for x in rest if x != b]
        for sub in matchings_for(rem):
            m = list(sub)
            m[a] = b
            m[b] = a
            res.append(m)
    return res


def check_finite_pl(H, cols, M):
    ht = [len(s) for s in cols]
    w_stones = {(c, y) for c, s in enumerate(cols) for y, ch in enumerate(s) if ch == "W"}
    b_stones = {(c, y) for c, s in enumerate(cols) for y, ch in enumerate(s) if ch == "B"}
    wins = windows(H)
    pairs = [(c, M[c]) for c in range(6) if ht[c] % 2 == 1 and c < M[c]]
    for mask in range(1 << len(pairs)):
        o = [False] * 6
        for idx, (a, b) in enumerate(pairs):
            o[a] = bool((mask >> idx) & 1)
            o[b] = not o[a]
        is_cw = lambda c, y: ht[c] % 2 == 1 and y == ht[c] and o[c]
        is_cb = lambda c, y: ht[c] % 2 == 1 and y == ht[c] and not o[c]
        is_uw = lambda c, y: (ht[c] + (ht[c] % 2)) <= y < H and (y % 2 == 1)
        is_lb = lambda c, y: (ht[c] + (ht[c] % 2)) <= y < H and (y % 2 == 0)
        w_full = {(c, y) for c in range(6) for y in range(H) if (c, y) in w_stones or is_uw(c, y) or is_cw(c, y)}
        if not any(all(cell in w_full for cell in w) for w in wins):
            return False
        cand_b = {(c, y) for c in range(6) for y in range(H) if (c, y) in b_stones or is_lb(c, y) or is_cb(c, y)}
        for w in wins:
            if not all(cell in cand_b for cell in w):
                continue
            if not any(ht[c] <= y for (c, y) in w):
                return False
            for last, (lc, ly) in enumerate(w):
                if ly < ht[lc]:
                    continue
                if any(j != last and jc == lc and jy > ly for j, (jc, jy) in enumerate(w)):
                    continue
                fw = set(w_stones)
                for c in range(6):
                    lo_v = ht[c] + (ht[c] % 2)
                    for y in range(lo_v, H):
                        if y % 2 == 1:
                            if any(ck == c and ht[c] <= rk and (y < rk or (k != last and lo_v <= rk and y <= rk + 1)) for k, (ck, rk) in enumerate(w)):
                                fw.add((c, y))
                    if ht[c] % 2 == 1 and o[c]:
                        yc = ht[c]
                        if yc < H and any((ck == c or ck == M[c]) and (ht[ck] < rk or (rk == ht[ck] and ht[ck] % 2 == 1 and k != last)) for k, (ck, rk) in enumerate(w)):
                            fw.add((c, yc))
                if not any(all(cell in fw for cell in w2) for w2 in wins):
                    return False
    return True


def lift_tree_expr(row_exprs, indent="  "):
    n = len(row_exprs)
    if n == 0:
        return ".empty"
    if n == 1:
        return f".single {row_exprs[0]}"
    # Use lift_tree% for chunks up to 64 rows; join larger arrays via LiftTree.fork
    def split_chunks(lo, hi):
        width = hi - lo
        if width <= 64:
            body = ", ".join(row_exprs[lo:hi])
            return f"(lift_tree% [{body}])"
        mid = lo + width // 2
        nl = mid - lo
        nr = hi - mid
        return f"(@LiftTree.fork {nl} {nr} {split_chunks(lo, mid)} {split_chunks(mid, hi)})"
    return split_chunks(0, n)


def emit_rows_tree_module(out_dir: Path, mod_prefix: str, total_rows: int, node_exprs: list, header_defs: list, row_chunk: int = 200):
    """Split huge LiftCertNode tables across DataChunk files if large so Lean elaboration stays fast & low-RAM."""
    out_dir.mkdir(parents=True, exist_ok=True)
    if total_rows <= row_chunk:
        src = [
            "import CeilingAndTallCol",
            f"namespace PairLeaf180.AllEven.{mod_prefix}",
            "open PairLeaf180.AllEven",
            "set_option maxRecDepth 400000",
            "set_option maxHeartbeats 0",
        ] + header_defs + [
            f"def tree : LiftTree {total_rows} := {lift_tree_expr(node_exprs)}",
            f"end PairLeaf180.AllEven.{mod_prefix}",
        ]
        p = out_dir / "Data.lean"
        p.write_text("\n".join(src) + "\n", encoding="utf-8")
        return [f"{mod_prefix}.Data"], f"{mod_prefix}.Data"

    # Split into C_0, C_1, ... chunk modules joined cleanly in Data.lean
    chunk_mods = []
    chunk_refs = []
    for ci, start in enumerate(range(0, total_rows, row_chunk)):
        end = min(total_rows, start + row_chunk)
        cnt = end - start
        cname = f"DataC{ci}"
        cmod = f"{mod_prefix}.{cname}"
        csrc = [
            "import CeilingAndTallCol",
            f"namespace PairLeaf180.AllEven.{mod_prefix}",
            "open PairLeaf180.AllEven",
            "set_option maxRecDepth 400000",
            "set_option maxHeartbeats 0",
            "private def fn6 {α : Type} (a b c d e f : α) (k : Fin 6) : α := match k.val with",
            "  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f",
            f"def chunk{ci} : LiftTree {cnt} := {lift_tree_expr(node_exprs[start:end])}",
            f"end PairLeaf180.AllEven.{mod_prefix}",
        ]
        (out_dir / f"{cname}.lean").write_text("\n".join(csrc) + "\n", encoding="utf-8")
        chunk_mods.append(cmod)
        chunk_refs.append((cnt, f"chunk{ci}"))

    def join_chunks(lo, hi):
        if hi - lo == 1:
            return chunk_refs[lo][1], chunk_refs[lo][0]
        mid = (lo + hi) // 2
        le, ln = join_chunks(lo, mid)
        re, rn = join_chunks(mid, hi)
        return f"(@LiftTree.fork {ln} {rn} {le} {re})", ln + rn

    tree_e, tree_n = join_chunks(0, len(chunk_refs))
    assert tree_n == total_rows
    imports = "\n".join(f"import {m}" for m in chunk_mods)
    dsrc = [
        imports,
        f"namespace PairLeaf180.AllEven.{mod_prefix}",
        "open PairLeaf180.AllEven",
        "set_option maxRecDepth 400000",
        "set_option maxHeartbeats 0",
    ] + header_defs + [
        f"def tree : LiftTree {total_rows} := {tree_e}",
        f"end PairLeaf180.AllEven.{mod_prefix}",
    ]
    (out_dir / "Data.lean").write_text("\n".join(dsrc) + "\n", encoding="utf-8")
    return chunk_mods + [f"{mod_prefix}.Data"], f"{mod_prefix}.Data"


def emit_ceiling_cert(tsv_path: Path, pkg_rel: str, shard_size: int = 128, kernel_rows: int = 4):
    """Emit Ceiling Data + Shards + Main proving `win (H : Nat) : SW.WWin false (pureAirPos H rootCols)`."""
    with gzip.open(tsv_path, "rt") as f:
        hdr = f.readline().split()
        assert hdr[0] == "#" and hdr[1] == "C4W6_CAP_TSV_V1"
        K = int(hdr[2])
        atK = int(hdr[3]) == 1
        root_words = hdr[4:]
        raw_rows, order_keys = {}, []
        s_stride, mask_k = K + 1, (1 << K) - 1
        for line in f:
            parts = line.split()
            if not parts:
                continue
            b, m, mv = int(parts[0], 16), int(parts[1], 16), parts[2]
            cols = ["".join("B" if (((b >> (c * s_stride)) >> r) & 1) else "W"
                            for r in range(((m >> (c * s_stride)) & mask_k).bit_count()))
                    for c in range(6)]
            key = ceiling_key(K, cols)
            raw_rows[key] = (cols, mv)
            order_keys.append(key)

    root_cols = ["" if x == "." else x for x in root_words]
    rk = ceiling_key(K, root_cols)
    idx_of = {rk: 0}
    ordered = [rk]
    for k in order_keys:
        if k != rk:
            idx_of[k] = len(ordered)
            ordered.append(k)

    node_exprs = []
    for k in ordered:
        cols, mv = raw_rows[k]
        if mv == "PL":
            odd = [c for c in range(6) if len(cols[c]) % 2 == 1]
            cands = matchings_for(odd)
            chosen = None
            for cand in cands:
                if check_finite_pl(K + 2, cols, cand) and (not atK or check_finite_pl(K, cols, cand)):
                    chosen = cand
                    break
            assert chosen is not None, f"PL failed in {tsv_path} on {cols}"
            ins = f".pairLeaf (fn6 {' '.join(str(x) for x in chosen)})"
        else:
            ent = []
            for c in range(6):
                ch = mv[c]
                if ch == "-":
                    ent.append("none")
                else:
                    e = int(ch) - 1
                    nc = list(cols)
                    nc[c] += "B"
                    nc[e] += "W"
                    nk = ceiling_key(K, nc)
                    ent.append(f"some ({e}, .node {idx_of[nk]})" if nk in idx_of else f"some ({e}, .win)")
            ins = ".replies (fn6 " + " ".join(f"({x})" for x in ent) + ")"
        node_exprs.append(f"⟨{k}, {ins}, .unused⟩")

    mod_prefix = f"PairLeaf180.AllEven.{pkg_rel}"
    out_dir = LEAN_ROOT.joinpath(*pkg_rel.split("."))
    header_defs = [
        "private def w (s : String) : List Bool := s.toList.map fun c => c == 'W'",
        "private def colsOf (a b c d e f : String) : Columns := fun (k : Fin 6) => match k.val with",
        "  | 0 => w a | 1 => w b | 2 => w c | 3 => w d | 4 => w e | _ => w f",
        "def rootCols : Columns := colsOf " + " ".join(f'"{c}"' for c in root_cols),
        "private def fn6 {α : Type} (a b c d e f : α) (k : Fin 6) : α := match k.val with",
        "  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f",
    ]
    emit_rows_tree_module(out_dir, pkg_rel, len(ordered), node_exprs, header_defs, row_chunk=256)

    atK_str = "true" if atK else "false"
    minH = K if atK else (K + 2)
    n_rows = len(ordered)
    shards = []
    lengths = []
    proofs = []
    for start in range(0, n_rows, shard_size):
        cnt = min(shard_size, n_rows - start)
        bname = f"B{start}"
        bmod = f"{pkg_rel}.{bname}"
        bsrc = [
            f"import {pkg_rel}.Data",
            f"namespace {mod_prefix}",
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 400000",
            f"theorem block{start} : IndexedLiftCert.checkCeilingBlock {K} {atK_str} rootCols tree {start} {cnt} = true := by",
            f"  decide_lift_block {kernel_rows}",
            f"end {mod_prefix}",
        ]
        (out_dir / f"{bname}.lean").write_text("\n".join(bsrc) + "\n", encoding="utf-8")
        shards.append(bmod)
        lengths.append(str(cnt))
        proofs.append(f"block{start}")

    shard_imports = "\n".join(f"import {s}" for s in shards)
    msrc = [
        shard_imports if shards else f"import {pkg_rel}.Data",
        f"namespace {mod_prefix}",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 400000",
        f"private theorem header : ceilingHeaderOK {K} rootCols tree = true := by decide +kernel",
        f"private def lengths : List Nat := [{', '.join(lengths)}]",
        f"private theorem cover : {n_rows} ≤ lengths.sum := by decide +kernel",
        f"private theorem blocks : CeilingBlocksOK {K} {atK_str} rootCols tree 0 lengths :=",
        f"  ⟨{', '.join(proofs)}, trivial⟩",
        f"theorem win (H : Nat) (even : H % 2 = 0) (height : {minH} ≤ H) :",
        f"    SW.WWin false (pureAirPos H rootCols) :=",
        f"  ceiling_tree_of_blocks header lengths cover blocks even (by simpa using height)",
        f"end {mod_prefix}",
    ]
    (out_dir / "Main.lean").write_text("\n".join(msrc) + "\n", encoding="utf-8")
    return out_dir, len(ordered), len(shards)


def emit_tallcol_cert(tsv_path: Path, pkg_rel: str, tall_col: int, prefix_str: str, shard_size: int = 128, kernel_rows: int = 4):
    """Emit TallCol Data + Shards + Main proving `win (j H : Nat) : SW.WWin false (tallColExtendedPos H rootCols tallCol pre j)`."""
    with gzip.open(tsv_path, "rt") as f:
        hdr = f.readline().split()
        if hdr[1] == "C4W6_TALL3_V1":
            d = int(hdr[2])
            token = int(hdr[3])
            root_words = hdr[4:]
        elif hdr[1] == "C4W6_TALL3_GEN_V1":
            d = int(hdr[2])
            token = int(hdr[3])
            prefix_str = hdr[4]
            root_words = hdr[5:]
        else:
            raise ValueError(f"Unknown tall header: {hdr}")

        assert token == 1 and root_words[tall_col] == "T"
        s_stride = d + 4
        mask_d = (1 << d) - 1
        root_cols = ["" if (c == tall_col or root_words[c] == ".") else root_words[c] for c in range(6)]
        root_bal = sum(s.count("B") - s.count("W") for s in root_cols)

        raw_rows = {}
        order_ids = []
        for line in f:
            parts = line.split()
            if not parts:
                continue
            b = int(parts[0], 16)
            m = int(parts[1], 16)
            unused = (parts[2] == "1")
            mv = parts[3]
            cols = []
            for c in range(6):
                if c == tall_col:
                    cols.append("")
                else:
                    mc = (m >> (c * s_stride)) & mask_d
                    bc = (b >> (c * s_stride)) & mask_d
                    hc = mc.bit_count()
                    cols.append("".join("B" if ((bc >> r) & 1) else "W" for r in range(hc)))
            bal = sum(s.count("B") - s.count("W") for s in cols)
            if unused and bal == root_bal:
                res = ".unused"
            elif not unused and bal == root_bal - 1:
                res = ".black"
            elif not unused and bal == root_bal + 1:
                res = ".white"
            else:
                raise ValueError(f"Bad balance {bal} vs {root_bal}, unused={unused}")
            rid = (ceiling_key(d, cols), res)
            raw_rows[rid] = (cols, res, mv)
            order_ids.append(rid)

    rk = (ceiling_key(d, root_cols), ".unused")
    idx_of = {rk: 0}
    ordered = [rk]
    for rid in order_ids:
        if rid != rk:
            idx_of[rid] = len(ordered)
            ordered.append(rid)

    node_exprs = []
    for rid in ordered:
        k_val, res = rid
        cols, _, mv = raw_rows[rid]
        ent = []
        for c in range(6):
            ch = mv[c]
            if ch == "-":
                ent.append("none")
            else:
                e = int(ch) - 1
                nc = list(cols)
                if c != tall_col:
                    nc[c] += "B"
                if e != tall_col:
                    nc[e] += "W"
                if c == tall_col:
                    nres = ".black"
                elif e == tall_col:
                    nres = ".white"
                else:
                    nres = res
                nk = (ceiling_key(d, nc), nres)
                ent.append(f"some ({e}, .node {idx_of[nk]})" if nk in idx_of else f"some ({e}, .win)")
        ins = ".replies (fn6 " + " ".join(f"({x})" for x in ent) + ")"
        node_exprs.append(f"⟨{k_val}, {ins}, {res}⟩")

    q = len(prefix_str)
    pre_lean = "w \"" + prefix_str + "\""
    mod_prefix = f"PairLeaf180.AllEven.{pkg_rel}"
    out_dir = LEAN_ROOT.joinpath(*pkg_rel.split("."))
    header_defs = [
        "private def w (s : String) : List Bool := s.toList.map fun c => c == 'W'",
        "private def colsOf (a b c d e f : String) : Columns := fun (k : Fin 6) => match k.val with",
        "  | 0 => w a | 1 => w b | 2 => w c | 3 => w d | 4 => w e | _ => w f",
        "def rootCols : Columns := colsOf " + " ".join(f'"{c}"' for c in root_cols),
        f"def pre : List Bool := {pre_lean}",
        "private def fn6 {α : Type} (a b c d e f : α) (k : Fin 6) : α := match k.val with",
        "  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f",
    ]
    emit_rows_tree_module(out_dir, pkg_rel, len(ordered), node_exprs, header_defs, row_chunk=256)

    n_rows = len(ordered)
    shards = []
    lengths = []
    proofs = []
    for start in range(0, n_rows, shard_size):
        cnt = min(shard_size, n_rows - start)
        bname = f"B{start}"
        bmod = f"{pkg_rel}.{bname}"
        bsrc = [
            f"import {pkg_rel}.Data",
            f"namespace {mod_prefix}",
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 400000",
            f"theorem block{start} : IndexedLiftCert.checkTallColBlock {d} {tall_col} pre rootCols tree {start} {cnt} = true := by",
            f"  decide_lift_block {kernel_rows}",
            f"end {mod_prefix}",
        ]
        (out_dir / f"{bname}.lean").write_text("\n".join(bsrc) + "\n", encoding="utf-8")
        shards.append(bmod)
        lengths.append(str(cnt))
        proofs.append(f"block{start}")

    shard_imports = "\n".join(f"import {s}" for s in shards)
    msrc = [
        shard_imports if shards else f"import {pkg_rel}.Data",
        f"namespace {mod_prefix}",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 400000",
        f"private theorem header : tallcolHeaderOK {d} {q} {tall_col} rootCols pre tree = true := by decide +kernel",
        f"private def lengths : List Nat := [{', '.join(lengths)}]",
        f"private theorem cover : {n_rows} ≤ lengths.sum := by decide +kernel",
        f"private theorem blocks : TallColBlocksOK {d} {tall_col} pre rootCols tree 0 lengths :=",
        f"  ⟨{', '.join(proofs)}, trivial⟩",
        f"theorem win (j H : Nat) (even : H % 2 = 0) (height : max {d} ({q} + 2 * j + 1) ≤ H) :",
        f"    SW.WWin false (tallColExtendedPos H rootCols {tall_col} pre j) :=",
        f"  tallcol_tree_of_blocks header lengths cover blocks j H even height",
        f"end {mod_prefix}",
    ]
    (out_dir / "Main.lean").write_text("\n".join(msrc) + "\n", encoding="utf-8")
    return out_dir, len(ordered), len(shards)


def emit_finite_pl(tsv_path: Path, pkg_rel: str):
    """Emit FinitePL module proving `win : SW.WWin false (pos6ToPos H root)`."""
    ACTION_BASE = 823579
    PAYLOAD_BASE = ACTION_BASE ** 6

    def pack6(base, vals):
        acc = 0
        for i in range(5, -1, -1):
            acc = acc * base + vals[i]
        return acc

    def pack6_msb(base, vals):
        acc = 0
        for i in range(6):
            acc = acc * base + vals[i]
        return acc

    def pack_state17(bm, ht):
        return pack6_msb(65537, bm) * (17 ** 6) + pack6_msb(17, ht)

    with gzip.open(tsv_path, "rt") as f:
        hdr = f.readline().split()
        assert hdr[0] == "#" and hdr[1] == "C4W6_FINITE_PL_V1"
        H = int(hdr[2])
        S = H + 1
        root_words = hdr[3:]
        rows = {}
        for line in f:
            parts = line.split()
            if not parts:
                continue
            b, m, tag = int(parts[0], 16), int(parts[1], 16), parts[2]
            bm, ht = [], []
            for c in range(6):
                mv_c = (m >> (c * S)) & ((1 << H) - 1)
                bv_c = (b >> (c * S)) & ((1 << H) - 1)
                bm.append(bv_c)
                ht.append(mv_c.bit_count())
            rows[pack_state17(bm, ht)] = (bm, ht, tag)

    def push(bm, ht, c, is_white):
        nb, nh = list(bm), list(ht)
        if not is_white:
            nb[c] |= (1 << nh[c])
        nh[c] += 1
        return nb, nh

    def has_four_white(bm, ht):
        wmask = [(((1 << ht[c]) - 1) ^ bm[c]) for c in range(6)]
        for c in range(6):
            x = wmask[c]
            if x & (x >> 1) & (x >> 2) & (x >> 3):
                return True
        for c in range(3):
            for r in range(H):
                if all(((wmask[c + i] >> r) & 1) for i in range(4)):
                    return True
                if r + 3 < H:
                    if all(((wmask[c + i] >> (r + i)) & 1) for i in range(4)):
                        return True
                    if all(((wmask[c + i] >> (r + 3 - i)) & 1) for i in range(4)):
                        return True
        return False

    words_sorted = []
    for k, (bm, ht, tag) in sorted(rows.items()):
        if tag.startswith("PL:"):
            continue
        actions = []
        for c in range(6):
            ch = tag[c]
            if ch == "-":
                actions.append(6)
            else:
                w = int(ch) - 1
                b1, h1 = push(bm, ht, c, False)
                b2, h2 = push(b1, h1, w, True)
                if has_four_white(b2, h2):
                    tag_val = 0
                else:
                    k2 = pack_state17(b2, h2)
                    r2_tag = rows[k2][2]
                    if r2_tag.startswith("PL:"):
                        ms = r2_tag[3:]
                        M = list(range(6))
                        if ms != "VERT":
                            for item in ms.split(","):
                                a_i, b_i = map(int, item.split("-"))
                                M[a_i] = b_i
                                M[b_i] = a_i
                        tag_val = 5 + pack6(7, M)
                    else:
                        tag_val = 3
                actions.append(w + 7 * tag_val)
        words_sorted.append(k * PAYLOAD_BASE + pack6(ACTION_BASE, actions))

    def pack_ctree_balanced(items):
        if not items:
            return ".leaf"
        mid = len(items) // 2
        return f"(.node {pack_ctree_balanced(items[:mid])} {items[mid]} {pack_ctree_balanced(items[mid + 1:])})"

    mod_prefix = f"PairLeaf180.AllEven.{pkg_rel}"
    out_dir = LEAN_ROOT.joinpath(*pkg_rel.split("."))
    out_dir.mkdir(parents=True, exist_ok=True)
    for old_f in out_dir.glob("*.lean"):
        old_f.unlink()
    olean_dir = LEAN_ROOT / ".lake" / "build" / "lib" / "lean" / Path(*pkg_rel.split("."))
    if olean_dir.exists():
        for old_ol in olean_dir.glob("*.olean"):
            old_ol.unlink()

    rbm, rht = [], []
    for s in root_words:
        if s == ".":
            rbm.append(0)
            rht.append(0)
        else:
            rht.append(len(s))
            rbm.append(sum((1 << r) for r, ch in enumerate(s) if ch == "B"))
    rk = pack_state17(rbm, rht)

    # Small certificates stay single-file; larger ones shard via Top + DataC* + B* + treeAllOK_node (as in W6x6Z).
    leaf_cap = 24
    if len(words_sorted) <= leaf_cap:
        src = [
            "import FiniteCertChecker",
            f"namespace {mod_prefix}",
            "open PairLeaf180.AllEven",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            "def root : Pos6 := Pos6.ofFields " + " ".join(str(x) for x in rbm + rht),
            f"def tree : CTree Nat := {pack_ctree_balanced(words_sorted)}",
            f"theorem cert_ok : finiteCertOK {H} (compactDAG tree) root {rk} = true := by decide +kernel",
            f"theorem win : SW.WWin false (pos6ToPos {H} root) := finiteCert_sound cert_ok",
            f"end {mod_prefix}",
        ]
        (out_dir / "Main.lean").write_text("\n".join(src) + "\n", encoding="utf-8")
        return out_dir, len(words_sorted), 1

    leaf_chunks = []  # list of (cid, expr_str)
    internal_nodes = []  # post-order (nid, l_ref, mid_val, r_ref, l_ok, r_ok)

    def build_sharded(lo, hi):
        if lo >= hi:
            return ".leaf", "rfl"
        if hi - lo <= leaf_cap:
            cid = len(leaf_chunks)
            leaf_chunks.append((cid, pack_ctree_balanced(words_sorted[lo:hi])))
            return f"c_{cid}", f"c_{cid}_ok"
        mid = (lo + hi) // 2
        l_ref, l_ok = build_sharded(lo, mid)
        r_ref, r_ok = build_sharded(mid + 1, hi)
        nid = len(internal_nodes)
        internal_nodes.append((nid, l_ref, words_sorted[mid], r_ref, l_ok, r_ok))
        return f"n_{nid}", f"n_{nid}_ok"

    top_ref, top_ok = build_sharded(0, len(words_sorted))

    data_chunks_per_file = 8
    data_chunk_mods = []
    for di in range(0, len(leaf_chunks), data_chunks_per_file):
        grp = leaf_chunks[di : di + data_chunks_per_file]
        dname = f"DataC{di // data_chunks_per_file}"
        data_chunk_mods.append(f"{pkg_rel}.{dname}")
        dlines = [
            "import FiniteCertChecker",
            f"namespace {mod_prefix}",
            "open PairLeaf180.AllEven",
            "set_option maxRecDepth 200000",
        ]
        for cid, cexpr in grp:
            dlines.append(f"def c_{cid} : CTree Nat := {cexpr}")
        dlines.append(f"end {mod_prefix}")
        (out_dir / f"{dname}.lean").write_text("\n".join(dlines) + "\n", encoding="utf-8")

    # Data.lean defines root, bottom-up internal tree nodes, abbrev t, abbrev checkFn
    top_lines = (
        ["import FiniteCertChecker"]
        + [f"import {m}" for m in data_chunk_mods]
        + [
            f"namespace {mod_prefix}",
            "open PairLeaf180.AllEven",
            "set_option maxRecDepth 200000",
            "def root : Pos6 := Pos6.ofFields " + " ".join(str(x) for x in rbm + rht),
        ]
    )
    for nid, l_ref, mid_val, r_ref, _, _ in internal_nodes:
        top_lines.append(f"def n_{nid} : CTree Nat := .node {l_ref} {mid_val} {r_ref}")
    top_lines += [
        f"abbrev t : CTree Nat := {top_ref}",
        f"abbrev checkFn : Nat → Bool := nodeOK {H} (compactDAG t)",
        f"end {mod_prefix}",
    ]
    (out_dir / "Data.lean").write_text("\n".join(top_lines) + "\n", encoding="utf-8")

    proofs_per_file = 4
    shard_mods = []
    for bi in range(0, len(leaf_chunks), proofs_per_file):
        grp = leaf_chunks[bi : bi + proofs_per_file]
        bname = f"B{bi // proofs_per_file}"
        shard_mods.append(f"{pkg_rel}.{bname}")
        blines = [
            f"import {pkg_rel}.Data",
            f"namespace {mod_prefix}",
            "open PairLeaf180.AllEven",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
        ]
        for cid, _ in grp:
            blines.append(f"theorem c_{cid}_ok : treeAllOK checkFn c_{cid} = true := by decide +kernel")
        blines.append(f"end {mod_prefix}")
        (out_dir / f"{bname}.lean").write_text("\n".join(blines) + "\n", encoding="utf-8")

    mlines = (
        [f"import {pkg_rel}.Data"]
        + [f"import {m}" for m in shard_mods]
        + [
            f"namespace {mod_prefix}",
            "open PairLeaf180.AllEven",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
        ]
    )
    for nid, _, _, _, l_ok, r_ok in internal_nodes:
        mlines.append(
            f"theorem n_{nid}_ok : treeAllOK checkFn n_{nid} = true := treeAllOK_node (by decide +kernel) {l_ok} {r_ok}"
        )
    mlines += [
        f"theorem tree_ok : treeAllOK checkFn t = true := {top_ok}",
        f"theorem root_ok : childOK (compactDAG t) root {rk} false = true := by decide +kernel",
        f"theorem win : SW.WWin false (pos6ToPos {H} root) := finiteDAG_sound tree_ok root_ok",
        f"end {mod_prefix}",
    ]
    (out_dir / "Main.lean").write_text("\n".join(mlines) + "\n", encoding="utf-8")
    return out_dir, len(words_sorted), len(shard_mods)


def generate_pureair_suite(prefixes=None):
    specs = []
    # 1. op34_upB8 M5W4 (B5 -> W4)
    specs.append(("ceil", BASE / "stage4_assets/b3_a33/tables/M5W4_K8_L1.tsv.gz", "Generated.PureAir.M5W4"))
    # 2. op34_upB8_m6_REAL_W4_K8 (B6 -> W4)
    specs.append(("ceil", BASE / "ceiling_a4/op34_upB8_m6_REAL_W4_K8.tsv.gz", "Generated.PureAir.M6W4"))
    # 3. M3B{1,2,4,5,6} superseded directly by gap_j34_3_{1,2,5,6}.table + A3_4.table in PureAirCerts.lean
    # 4. A33_W4_B{1,2,3,4,6}_K8
    for b in (1, 2, 3, 4, 6):
        specs.append(("ceil", BASE / f"ceiling_b3/A33_W4_B{b}_K8.tsv.gz", f"Generated.PureAir.A33B{b}"))
    # 5. X_B* (j=0), J1B* (j=1), J2B* (j=2)
    b_w_x = [(1, 1), (2, 3), (4, 4), (5, 5), (6, 5)]
    for b, w in b_w_x:
        specs.append(("ceil", BASE / f"stage4_assets/b3_a33/tables/X_B{b}W{w}_K8_L1.tsv.gz", f"Generated.PureAir.XB{b}"))
    b_w_j = [(1, 1), (2, 3), (4, 3), (5, 5), (6, 3)]
    for b, w in b_w_j:
        specs.append(("ceil", BASE / f"stage4_assets/b3_a33/tables/J1B{b}W{w}_K8_L1.tsv.gz", f"Generated.PureAir.J1B{b}"))
        specs.append(("ceil", BASE / f"stage4_assets/b3_a33/tables/J2B{b}W{w}_K10_L1.tsv.gz", f"Generated.PureAir.J2B{b}"))
    # 6. X1_B3_H8, X2_B3_H10, A46_j1B3_H8
    specs.append(("fin", BASE / "finite_certs/X1_B3_H8.tsv.gz", "Generated.PureAir.X1Fin"))
    specs.append(("fin", BASE / "finite_certs/X2_B3_H10.tsv.gz", "Generated.PureAir.X2Fin"))
    specs.append(("fin", BASE / "finite_certs/A46_j1B3_H8.tsv.gz", "Generated.PureAir.A46Fin"))
    # 7. A4_{2,3,4,5}, A46_B3W3_B*, A46_j1_B*_K8
    specs.append(("ceil", BASE / "ceiling_a4/A4_2_W1_K8.tsv.gz", "Generated.PureAir.A4_2"))
    specs.append(("ceil", BASE / "ceiling_a4/A4_3_W1_K8.tsv.gz", "Generated.PureAir.A4_3"))
    specs.append(("ceil", BASE / "ceiling_a4/A4_4_W1_K8.tsv.gz", "Generated.PureAir.A4_4"))
    specs.append(("ceil", BASE / "ceiling_a4/A4_5_W5_K8.tsv.gz", "Generated.PureAir.A4_5"))
    for b in (1, 2, 4, 5, 6):
        specs.append(("ceil", BASE / f"ceiling_a4/A46_B3W3_B{b}_K8.tsv.gz", f"Generated.PureAir.A46B{b}"))
        specs.append(("ceil", BASE / f"ceiling_a4/A46_j1_B{b}_K8.tsv.gz", f"Generated.PureAir.A46J1B{b}"))
    # 8. TallCol certs
    specs.append(("tall", BASE / "stage4_assets/b3_a33/tables/tall_X_D10_t1.tsv.gz", 2, "WBWBWBWBWBW", "Generated.PureAir.TallX"))
    specs.append(("tall", BASE / "ceiling_a4/tall_A46_q9_D8.tsv.gz", 2, "WWWBWBWBW", "Generated.PureAir.TallA46"))
    # 9. #11 (A4_1 = W 8 BB . WW BWB . .) PureAir certs (plus A4air_a*.table in SWTables)
    for b in (1, 2, 4, 5, 6):
        specs.append(("ceil", BASE / f"ceiling_b4/A4air_a_B{b}_K8.tsv.gz", f"Generated.PureAir.A41B{b}"))
    for b in (2, 4, 5, 6):
        specs.append(("ceil", BASE / f"ceiling_b4/A4air_a_j1_B{b}_K8.tsv.gz", f"Generated.PureAir.A41J1B{b}"))
    specs.append(("fin", BASE / "finite_certs/A41_j1B3_H8.tsv.gz", "Generated.PureAir.A41Fin"))
    specs.append(("tall", BASE / "ceiling_b4/tall_A4air_a_q9_D8.tsv.gz", 2, "WWWBWBWBW", "Generated.PureAir.TallA41"))

    total_rows = 0
    total_shards = 0
    for item in specs:
        kind = item[0]
        pkg = item[-1]
        if prefixes and not any(pkg.endswith("." + pr) or pr in pkg for pr in prefixes):
            continue
        if kind == "ceil":
            _, path, pkg = item
            _, nr, ns = emit_ceiling_cert(path, pkg, shard_size=128, kernel_rows=4)
        elif kind == "fin":
            _, path, pkg = item
            _, nr, ns = emit_finite_pl(path, pkg)
        elif kind == "tall":
            _, path, tc, pre, pkg = item
            _, nr, ns = emit_tallcol_cert(path, pkg, tc, pre, shard_size=128, kernel_rows=4)
        total_rows += nr
        total_shards += ns
        print(f"Generated {pkg:32s}: rows={nr:7d} shards={ns:4d}")
    print(f"TOTAL PureAir certs={len(specs)}, rows={total_rows}, block_shards={total_shards}")


if __name__ == "__main__":
    import sys
    generate_pureair_suite(sys.argv[1:] if len(sys.argv) > 1 else None)

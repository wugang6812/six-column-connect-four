#!/usr/bin/env python3
"""
Independent pre-Lean Python auditor for unfolded hybrid witnesses (witness_root8_{14,22,34}.txt).
Verifies every node, variant completeness, forward G/C cut sequences, safeCtoGGate,
concrete PairLeaf leaves, membership AND full internal closure (ROOT, LEAF PairLeaf,
NODE black variants -> TW, REPLY white variants -> W4 or TB) of every referenced
SW_TABLE_CERT table in tables_all_combined/, and CERTIFIED_LOCAL_W membership against
proved_pureair_roots.txt (whose all-even-H proofs reside in Lean 4 PureAirCerts.lean).
The Lean 4 kernel (C4W6AllEvenWin.lean) remains the sole trusted computing base.
"""
import argparse
from functools import lru_cache
import sys
from collections import Counter, defaultdict, deque
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen_pureair_certs import check_finite_pl, matchings_for


def has_four_cols(cols, H, who):
    for c in range(6):
        s = cols[c]
        for y in range(len(s) - 3):
            if s[y] == s[y + 1] == s[y + 2] == s[y + 3] == who:
                return True
    for c in range(3):
        for y in range(H):
            if all(y < len(cols[c + i]) and cols[c + i][y] == who for i in range(4)):
                return True
            if y + 3 < H:
                if all(y + i < len(cols[c + i]) and cols[c + i][y + i] == who for i in range(4)):
                    return True
                if all(y + 3 - i < len(cols[c + i]) and cols[c + i][y + 3 - i] == who for i in range(4)):
                    return True
    return False


def mirror_pos(H, cols):
    return (H, tuple(reversed(cols)))


def cpp_col_bits(s):
    v = 1 << len(s)
    for i, ch in enumerate(s):
        if ch == "B":
            v |= (1 << i)
    return v


def canon_key(H, cols):
    """Canonical symmetry key matching C++ keyOf/canon (col 5 MSB, bit=(1<<len)|Bmask)."""
    mcols = tuple(reversed(cols))
    ka = tuple(cpp_col_bits(cols[c]) for c in range(5, -1, -1))
    kb = tuple(cpp_col_bits(mcols[c]) for c in range(5, -1, -1))
    return (H, tuple(cols)) if ka <= kb else (H, mcols)


def landmarks_g(H, cols):
    lm = {0, H}
    for s in cols:
        lm.add(len(s))
        for i in range(1, len(s)):
            if s[i - 1] == s[i]:
                lm.add(i)
    return lm


def is_clear_g(H, cols, r):
    if r < 3 or r > H - 3:
        return False
    lm = landmarks_g(H, cols)
    return all(abs(r - l) >= 3 for l in lm)


def stretch_at_g(H, cols, r):
    out = []
    for s in cols:
        if len(s) > r:
            out.append(s[:r] + s[r] + s[r - 1] + s[r:])
        else:
            out.append(s)
    return (H + 2, tuple(out))


def variants_g(H, cols, c, ch):
    assert len(cols[c]) < H
    a = list(cols)
    a[c] = a[c] + ch
    res = [(H, tuple(a))]
    r = len(cols[c]) + 3
    if r <= H - 3 and is_clear_g(H, cols, r) and not is_clear_g(H, cols, r + 1):
        sh, sc = stretch_at_g(H, cols, r)
        sc2 = list(sc)
        sc2[c] = sc2[c] + ch
        res.append((sh, tuple(sc2)))
    return res


def cval(s, y1):
    if y1 <= 0:
        return "#"
    if y1 <= len(s):
        return s[y1 - 1]
    return "."


def cper(s, y1):
    return cval(s, y1) == cval(s, y1 - 2)


def admissible_cuts_c(H, cols):
    O = []
    for c in range(6):
        s = cols[c]
        n = len(s)
        opts = []
        seen = set()
        for p in range(1, n):
            st = s[:p] + s[p] + s[p - 1] + s[p:]
            L = 0
            for y in range(1, p + 2):
                if not cper(s, y):
                    L = y
            U = H + 3
            for y in range(p + 2, H + 3):
                if not (y <= H and cper(s, y)):
                    U = y
                    break
            key = (st, L, U)
            if key not in seen:
                seen.add(key)
                opts.append((st, L, U, True))
        if n + 1 <= H:
            L = 0
            for y in range(1, n + 3):
                if not cper(s, y):
                    L = y
            opts.append((s, L, H + 1, False))
        if not opts:
            return []
        O.append(opts)

    res = []
    seen_res = set()
    pick = [None] * 6

    def rec(c):
        if c == 6:
            q = (H + 2, tuple(pick[i][0] for i in range(6)))
            if q not in seen_res:
                seen_res.add(q)
                res.append((q, tuple(pick[i][1] for i in range(6))))
            return
        for o in O[c]:
            _, L, U, is_st = o
            if U - L < 4:
                continue
            ok = True
            for c2 in range(max(0, c - 3), c):
                _, L2, U2, _ = pick[c2]
                d = c - c2
                if U - L2 < d + 1 or U2 - L < d + 1:
                    ok = False
                    break
            if ok:
                pick[c] = o
                rec(c + 1)

    rec(0)
    return res


def variants_c(H, cols, c, ch):
    assert len(cols[c]) < H
    a = list(cols)
    a[c] = a[c] + ch
    a_pos = (H, tuple(a))
    out = [a_pos]
    seen = {a_pos}
    cuts_p = [q for q, _ in admissible_cuts_c(H, cols)]
    if not cuts_p:
        return out
    cuts_a = {q for q, _ in admissible_cuts_c(H, a_pos[1])}
    for sh, sc in cuts_p:
        if len(sc[c]) >= sh:
            continue
        b = list(sc)
        b[c] = b[c] + ch
        bp = (sh, tuple(b))
        if bp in cuts_a or bp in seen:
            continue
        seen.add(bp)
        out.append(bp)
    return out


def stretch_c_rank(H, cols, ks):
    cuts = admissible_cuts_c(H, cols)
    for q, rank in cuts:
        if rank == tuple(ks):
            return q
    return None


def safe_c_to_g(H, cols):
    cuts_c = [q for q, _ in admissible_cuts_c(H, cols)]
    if not cuts_c:
        return True
    g_imgs = {stretch_at_g(H, cols, r) for r in range(3, H - 2) if is_clear_g(H, cols, r)}
    if not g_imgs:
        return False
    return all(cp in g_imgs for cp in cuts_c)


def load_tables(table_dir):
    tb_map, tw_map = defaultdict(set), defaultdict(set)
    for p in sorted(Path(table_dir).glob("*.table")):
        with p.open("r", encoding="utf-8") as f:
            _ = f.readline()
            for line in f:
                toks = line.split()
                if not toks:
                    continue
                if toks[0] in ("TB", "TW") and len(toks) >= 8:
                    H = int(toks[1])
                    cols = tuple("" if x == "." else x for x in toks[2:8])
                    ck = canon_key(H, cols)
                    if toks[0] == "TB":
                        tb_map[p.name].add(ck)
                    else:
                        tw_map[p.name].add(ck)
    return tb_map, tw_map


def _mark_at_sw(H: int, s: str, y: int) -> bool:
    if y == H + 1 or y == H + 2:
        return True
    if 0 < y <= H:
        cy = s[y - 1] if y <= len(s) else "."
        y2 = y - 2
        if y2 == 0:
            c2 = "#"
        elif y2 <= len(s):
            c2 = s[y2 - 1]
        else:
            c2 = "."
        return cy != c2
    return False


def _column_bands_sw(H: int, s: str) -> list[tuple[int, int]]:
    n = len(s)
    poss = False
    for l in range(2, max(2, H - 2)):
        prev_ch = "#" if l - 1 == 0 else (s[l - 2] if l - 1 <= n else ".")
        cur_ch = s[l - 1] if l <= n else "."
        kind_ok = (l <= n and cur_ch != prev_ch) or (l == n + 2)
        if (
            kind_ok
            and _mark_at_sw(H, s, l)
            and not _mark_at_sw(H, s, l + 1)
            and not _mark_at_sw(H, s, l + 2)
            and not _mark_at_sw(H, s, l + 3)
        ):
            poss = True
            break
    if not poss:
        return []
    out = []
    for l in range(2, H + 1):
        prev_ch = "#" if l - 1 == 0 else (s[l - 2] if l - 1 <= n else ".")
        cur_ch = s[l - 1] if l <= n else "."
        if not _mark_at_sw(H, s, l):
            continue
        if not ((l <= n and cur_ch != prev_ch) or (l == n + 2)):
            continue
        for u in range(l + 4, H + 2):
            if not _mark_at_sw(H, s, u):
                continue
            if not (l <= n or (l == n + 2 and u == H + 1)):
                continue
            if all(not _mark_at_sw(H, s, y) for y in range(l + 1, u)):
                out.append((l, u))
    return out


def _predecessors_sw(H: int, cols: tuple[str, ...]):
    if H < 2:
        return []
    h_small = H - 2
    per_col = []
    for c in range(6):
        s = cols[c]
        n = len(s)
        cands = []
        if n <= h_small:
            for l, u in _column_bands_sw(h_small, s):
                if l == n + 2:
                    cands.append((s, l, u))
        for l in range(2, max(2, n - 1)):
            if l + 2 <= n and s[l:l + 2] == s[l - 2:l]:
                small_s = s[:l] + s[l + 2:]
                if len(small_s) <= h_small:
                    for bl, bu in _column_bands_sw(h_small, small_s):
                        if bl == l:
                            cands.append((small_s, bl, bu))
        if not cands:
            return []
        per_col.append(cands)

    res = []
    pick = [None] * 6

    def rec(c: int):
        if c == 6:
            res.append((h_small, tuple(pick[i][0] for i in range(6))))
            return
        for item in per_col[c]:
            _, l, u = item
            ok = True
            for c2 in range(max(0, c - 3), c):
                _, l2, u2 = pick[c2]
                need = (c - c2) + 1
                if l + need > u2 or l2 + need > u:
                    ok = False
                    break
            if ok:
                pick[c] = item
                rec(c + 1)

    rec(0)
    return res


def in_sw_cone_of(H: int, cols: tuple[str, ...], target_keys: set, min_h: int, memo: dict) -> bool:
    if canon_key(H, cols) in target_keys:
        return True
    state = (H, cols)
    cached = memo.get(state)
    if cached is not None:
        return cached
    if H < min_h + 2:
        memo[state] = False
        return False
    for qH, qCols in _predecessors_sw(H, cols):
        if in_sw_cone_of(qH, qCols, target_keys, min_h, memo):
            memo[state] = True
            return True
    memo[state] = False
    return False


def _validate_col_tok(tok: str) -> str:
    if tok == ".":
        return ""
    assert tok and all(ch in ("B", "W") for ch in tok), f"Invalid column token {tok!r}"
    return tok


def _assert_live_sw_board(H: int, cols: tuple[str, ...], ctx: str):
    assert H >= 2 and H % 2 == 0, f"{ctx}: invalid even height {H}"
    assert len(cols) == 6 and all(len(s) <= H for s in cols), f"{ctx}: column exceeds height {H}: {cols}"
    assert not has_four_cols(cols, H, "B"), f"{ctx}: has Black four-in-a-row: {H} {cols}"
    assert not has_four_cols(cols, H, "W"), f"{ctx}: has White four-in-a-row: {H} {cols}"
    assert any(len(s) < H for s in cols), f"{ctx}: no legal move (board full): {H} {cols}"


def verify_sw_table_closure(table_path: Path):
    """Independently verify full internal SW-table closure matching SWTableChecker.lean."""
    table_path = Path(table_path)
    assert table_path.exists(), f"Missing SW table file: {table_path}"
    lines = [ln.strip() for ln in table_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) >= 2, f"Truncated SW table {table_path}"

    hdr = lines[0].split()
    assert len(hdr) == 3 and hdr[0] == "CCLOSURE_TABLE_V1" and hdr[1] == "leafdepth", (
        f"Bad header in {table_path}: {lines[0]!r}"
    )
    int(hdr[2])

    rt = lines[1].split()
    assert len(rt) == 9 and rt[0] == "ROOT" and rt[1] in ("B", "W"), f"Bad ROOT line in {table_path}: {lines[1]!r}"
    white_root = rt[1] == "W"
    root_h = int(rt[2])
    root_cols = tuple(_validate_col_tok(x) for x in rt[3:9])
    _assert_live_sw_board(root_h, root_cols, f"{table_path.name} ROOT")

    leaves, nodes, whites = [], [], []
    for idx, ln in enumerate(lines[2:], start=3):
        toks = ln.split()
        if len(toks) == 9 and toks[0] == "TB" and toks[8] in ("LEAF", "NODE"):
            H = int(toks[1])
            cols = tuple(_validate_col_tok(x) for x in toks[2:8])
            if toks[8] == "LEAF":
                leaves.append((H, cols))
            else:
                nodes.append((H, cols))
        elif len(toks) == 10 and toks[0] == "TW" and toks[8] == "REPLY":
            H = int(toks[1])
            cols = tuple(_validate_col_tok(x) for x in toks[2:8])
            rep = int(toks[9])
            assert 1 <= rep <= 6, f"{table_path.name}:{idx} invalid REPLY {rep}"
            whites.append((H, cols, rep))
        else:
            raise AssertionError(f"{table_path.name}:{idx} malformed/unsupported record: {ln!r}")

    assert not (len(leaves) + len(nodes) == 0 and len(whites) == 0), f"Empty strategy table: {table_path}"

    tb_keys = {canon_key(H, cols) for H, cols in leaves} | {canon_key(H, cols) for H, cols in nodes}
    tw_keys = {canon_key(H, cols) for H, cols, _ in whites}
    root_ck = canon_key(root_h, root_cols)
    if white_root:
        assert root_ck in tw_keys, f"{table_path.name}: ROOT missing from TW rows"
    else:
        assert root_ck in tb_keys, f"{table_path.name}: ROOT missing from TB rows"

    min_tb_h = min((H for H, _ in leaves + nodes), default=0)
    min_tw_h = min((H for H, _, _ in whites), default=0)
    tw_memo, tb_memo = {}, {}

    for li, (H, cols) in enumerate(leaves):
        _assert_live_sw_board(H, cols, f"{table_path.name} TB LEAF #{li}")
        assert pair_leaf_full_cone_h16(H, cols), (
            f"{table_path.name} TB LEAF #{li} failed pair_leaf_full_cone_h16: {H} {cols}"
        )

    for ni, (H, cols) in enumerate(nodes):
        _assert_live_sw_board(H, cols, f"{table_path.name} TB NODE #{ni}")
        assert tw_keys, f"{table_path.name} has TB NODE #{ni} but zero TW rows"
        for c in range(6):
            if len(cols[c]) >= H:
                continue
            for vH, vCols in variants_c(H, cols, c, "B"):
                assert not has_four_cols(vCols, vH, "B"), (
                    f"{table_path.name} TB NODE #{ni} col {c + 1} variant allows B4: {vH} {vCols}"
                )
                assert any(len(s) < vH for s in vCols), (
                    f"{table_path.name} TB NODE #{ni} col {c + 1} variant fills board: {vH} {vCols}"
                )
                assert in_sw_cone_of(vH, vCols, tw_keys, min_tw_h, tw_memo), (
                    f"{table_path.name} TB NODE #{ni} col {c + 1} missing TW target for variant {vH} {vCols}"
                )

    for wi, (H, cols, rep) in enumerate(whites):
        _assert_live_sw_board(H, cols, f"{table_path.name} TW #{wi}")
        assert len(cols[rep - 1]) < H, f"{table_path.name} TW #{wi} illegal reply col {rep}: {H} {cols}"
        for vH, vCols in variants_c(H, cols, rep - 1, "W"):
            if has_four_cols(vCols, vH, "W"):
                continue
            assert any(len(s) < vH for s in vCols), (
                f"{table_path.name} TW #{wi} reply {rep} non-winning full board variant: {vH} {vCols}"
            )
            assert tb_keys and in_sw_cone_of(vH, vCols, tb_keys, min_tb_h, tb_memo), (
                f"{table_path.name} TW #{wi} reply {rep} missing TB target for variant {vH} {vCols}"
            )

    return len(leaves), len(nodes), len(whites)


def gap_lists_exact(H, cols):
    out = []
    for c in range(6):
        s = cols[c]
        n = len(s)
        ds = [y for y in range(1, H + 1) if not cper(s, y)]
        ds.append(H + 1)
        ds.append(H + 2)
        items = []
        for j in range(len(ds) - 1):
            l, u = ds[j], ds[j + 1]
            if l >= n + 2 and u == H + 1 and u - l >= 4:
                items.append((l, u, -1))
            elif 2 <= l <= n and u - l >= 4 and cval(s, l) != cval(s, l - 1):
                items.append((l, u, l - 1))
        if not items:
            return []
        out.append(items)
    return out


def pair_leaf_base(H, cols):
    if (H & 1) or all(len(s) >= H for s in cols):
        return []
    odd = [c for c in range(6) if len(cols[c]) < H and (len(cols[c]) & 1)]
    if len(odd) & 1:
        return []
    return [m for m in matchings_for(odd) if check_finite_pl(H, list(cols), m)]


@lru_cache(maxsize=262144)
def pair_leaf_full_cone_h16(H, cols):
    valid_base = pair_leaf_base(H, cols)
    if not valid_base:
        return False
    gs = gap_lists_exact(H, cols)
    if not gs:
        return True
    stone_shapes = []
    has_air = False
    cur = [None] * 6

    def rec(col):
        nonlocal has_air
        if col == 6:
            if all(cur[c][2] == -1 for c in range(6)):
                has_air = True
            else:
                stone_shapes.append(tuple(cur))
            return
        for g in gs[col]:
            ok = True
            for c2 in range(max(0, col - 3), col):
                d = col - c2
                if cur[c2][1] - g[0] < d + 1 or g[1] - cur[c2][0] < d + 1:
                    ok = False
                    break
            if ok:
                cur[col] = g
                rec(col + 1)

    rec(0)
    if has_air and max(len(s) for s in cols) > H - 2:
        return False
    if not stone_shapes:
        return True

    stone_shapes.sort(key=lambda sh: tuple(x[0] for x in sh))
    le_gs = lambda a, b: all(a[c][0] <= b[c][0] for c in range(6))

    def inflate(chain, ts):
        out_cols = []
        for c in range(6):
            s = cols[c]
            buf = []
            for p1 in range(1, len(s) + 1):
                buf.append(s[p1 - 1])
                for j, sh in enumerate(chain):
                    if sh[c][2] == p1 and ts[j] > 0:
                        buf.append((s[p1] + s[p1 - 1]) * ts[j])
            out_cols.append("".join(buf))
        return H + 2 * sum(ts), out_cols

    nS = len(stone_shapes)
    if nS >= 18:
        return False
    cap = H // 2 + 16
    all_cmp = all(le_gs(stone_shapes[i - 1], stone_shapes[i]) for i in range(1, nS))
    odd = [c for c in range(6) if len(cols[c]) < H and (len(cols[c]) & 1)]
    all_ms = matchings_for(odd)

    if all_cmp:
        for j in range(nS):
            t1 = [0] * nS
            t1[j] = 1
            ih, ic = inflate(stone_shapes, t1)
            if not any(check_finite_pl(ih, ic, m) for m in all_ms):
                return False
        for m in valid_base:
            ok = True
            for code in range((cap + 1) ** nS):
                tmp, ts = code, []
                for _ in range(nS):
                    ts.append(tmp % (cap + 1))
                    tmp //= (cap + 1)
                ih, ic = inflate(stone_shapes, ts)
                if not check_finite_pl(ih, ic, m):
                    ok = False
                    break
            if ok:
                return True
        for code in range((cap + 1) ** nS):
            tmp, ts = code, []
            for _ in range(nS):
                ts.append(tmp % (cap + 1))
                tmp //= (cap + 1)
            ih, ic = inflate(stone_shapes, ts)
            if not any(check_finite_pl(ih, ic, m) for m in all_ms):
                return False
        return True

    for mask in range(1, 1 << nS):
        chain = []
        valid = True
        for i in range(nS):
            if (mask >> i) & 1:
                if chain and not le_gs(chain[-1], stone_shapes[i]):
                    valid = False
                    break
                chain.append(stone_shapes[i])
        if not valid:
            continue
        k = len(chain)
        for code in range(cap ** k):
            tmp, ts = code, []
            for _ in range(k):
                ts.append(1 + (tmp % cap))
                tmp //= cap
            ih, ic = inflate(chain, ts)
            if not any(check_finite_pl(ih, ic, m) for m in all_ms):
                return False
    return True


EXPECTED_OPENING_ROOTS = {
    "14": ("G", "B", 8, ("B", "", "", "W", "", "")),
    "22": ("G", "B", 8, ("", "BW", "", "", "", "")),
    "34": ("G", "B", 8, ("", "", "B", "W", "", "")),
}


def normalize_opening_root_tag(tag):
    t = tag.strip()
    if t in EXPECTED_OPENING_ROOTS:
        return t
    for k in EXPECTED_OPENING_ROOTS:
        if t in (f"root8_{k}", f"8:{k}"):
            return k
    return None


def audit_witness(path, table_dir, cert_ext_path, allow_external_localw=False, verified_tables=None):
    if verified_tables is None:
        verified_tables = {}
    tb_map, tw_map = load_tables(table_dir)
    cert_ext = set()
    if cert_ext_path and Path(cert_ext_path).exists():
        for line in Path(cert_ext_path).read_text(encoding="utf-8").splitlines():
            toks = line.split()
            if len(toks) == 8:
                t, H = toks[0], int(toks[1])
                cols = tuple("" if x == "." else x for x in toks[2:8])
                cert_ext.add(("G", t, canon_key(H, cols)))

    roots = []
    states = {}
    edges = defaultdict(list)
    declared_n = None
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        toks = line.split()
        if not toks:
            continue
        if toks[0] == "PROOF_ROOT":
            roots.append((toks[1], int(toks[2])))
        elif toks[0] == "PROOF_STATE":
            nid = int(toks[1])
            mode, turn, H = toks[2], toks[3], int(toks[4])
            cols = tuple("" if x == "." else x for x in toks[5:11])
            endk = toks[11]
            extra = toks[12] if len(toks) > 12 else ""
            states[nid] = (mode, turn, H, cols, endk, extra)
        elif toks[0] == "PROOF_EDGE":
            edges[int(toks[1])].append((
                int(toks[2]), int(toks[3]), int(toks[4]), int(toks[5]),
                toks[6], int(toks[7]), toks[8]
            ))
        elif toks[0] == "PROOF_N":
            declared_n = int(toks[1])

    assert declared_n is not None and declared_n > 0, f"empty or missing PROOF_N in {path}"
    assert len(states) > 0, f"no PROOF_STATE records in {path}"
    assert len(roots) > 0, f"no PROOF_ROOT records in {path}"
    assert declared_n == len(states), f"PROOF_N {declared_n} != {len(states)}"
    print(f"=== Auditing {path}: {len(states)} states, {len(roots)} roots ===")

    end_counts = Counter()
    raw_end_counts = Counter()
    edge_counts = Counter()
    sw_refs = Counter()
    local_w_hits = []
    reachable = set()
    dq = deque()
    for rname, rid in roots:
        assert rid in states, f"missing root {rid}"
        reachable.add(rid)
        dq.append(rid)

    while dq:
        u = dq.popleft()
        mode, turn, H, cols, endk, extra = states[u]
        end_counts[f"{mode}_{turn}_{endk}"] += 1
        raw_end_counts[endk] += 1
        assert (H, cols) == canon_key(H, cols), f"non-canonical state {u}"
        assert not has_four_cols(cols, H, "B"), f"B4 at {u}"
        assert endk not in ("SETTLED_G", "LOCAL_C_CLOSURE", "NO_BANK", "NODE_CAP", "BLACK_FOUR", "DRAW"), f"bad endk {endk} at {u}"

        if endk == "NODE":
            assert any(len(s) < H for s in cols), f"non-live NODE {u}"
            assert not has_four_cols(cols, H, "W"), f"unpruned W4 at {u}"
            es = edges[u]
            assert es, f"no edges at NODE {u}"
            for _, _, _, dst, kind, _, _ in es:
                assert dst in states
                edge_counts[kind] += 1
                if dst not in reachable:
                    reachable.add(dst)
                    dq.append(dst)

            # Check CAST_CTOG single transition
            if len(es) == 1 and es[0][4] == "CAST_CTOG":
                assert mode == "C" and turn == "B"
                _, mv, vr, dst, kind, mir, wit = es[0]
                assert mv == 0 and vr == 0
                assert safe_c_to_g(H, cols), f"CAST_CTOG failed safeCtoGGate at {u}"
                assert safe_c_to_g_pure_air(H, cols), f"CAST_CTOG failed strict pure-air gate at {u}"
                dm, dt, dH, dcols, _, _ = states[dst]
                assert dm == "G" and dt == "B"
                curH, curC = mirror_pos(dH, dcols) if mir else (dH, dcols)
                if wit != "-":
                    for r in map(int, wit.split(",")):
                        assert is_clear_g(curH, curC, r)
                        curH, curC = stretch_at_g(curH, curC, r)
                assert (curH, curC) == (H, cols)
                continue

            # Normal move / variant checking
            expected_variants = {}
            if turn == "B":
                legal = [c for c in range(6) if len(cols[c]) < H]
                for c in legal:
                    vv = variants_g(H, cols, c, "B") if mode == "G" else variants_c(H, cols, c, "B")
                    for vi, q in enumerate(vv):
                        expected_variants[(c + 1, vi)] = q
            else:
                cm_set = {e[0] for e in es}
                assert len(cm_set) == 1
                cm = next(iter(cm_set))
                assert 1 <= cm <= 6 and len(cols[cm - 1]) < H
                vv = variants_g(H, cols, cm - 1, "W") if mode == "G" else variants_c(H, cols, cm - 1, "W")
                for vi, q in enumerate(vv):
                    expected_variants[(cm, vi)] = q

            assert len(es) == len(expected_variants), f"edge count mismatch at {u}: {len(es)} vs {len(expected_variants)}"
            for _, mv, vr, dst, kind, mir, wit in es:
                qH, qC = expected_variants.pop((mv, vr))
                dm, dt, dH, dcols, _, _ = states[dst]
                assert dt != turn
                if kind in ("RAW_G", "MUG"):
                    assert mode == "G" and dm == "G"
                    curH, curC = mirror_pos(dH, dcols) if mir else (dH, dcols)
                    if wit != "-":
                        for r in map(int, wit.split(",")):
                            assert is_clear_g(curH, curC, r)
                            curH, curC = stretch_at_g(curH, curC, r)
                    assert (curH, curC) == (qH, qC)
                elif kind in ("RAW_C", "MUCOL"):
                    assert dm == "C"
                    curH, curC = mirror_pos(dH, dcols) if mir else (dH, dcols)
                    if wit != "-":
                        for step in wit.split(";"):
                            ks = [int(x) for x in step.split(",")]
                            nxt = stretch_c_rank(curH, curC, ks)
                            assert nxt is not None, f"invalid C step {ks} at edge {u}->{dst}"
                            curH, curC = nxt
                    assert (curH, curC) == (qH, qC)
                elif kind == "CTOG":
                    assert mode == "C" and dm == "G"
                    assert safe_c_to_g(qH, qC), f"CTOG failed safeCtoGGate at {u}->{dst}"
                    assert safe_c_to_g_pure_air(qH, qC), f"CTOG failed strict pure-air gate at {u}->{dst}"
                    curH, curC = mirror_pos(dH, dcols) if mir else (dH, dcols)
                    if wit != "-":
                        for r in map(int, wit.split(",")):
                            assert is_clear_g(curH, curC, r)
                            curH, curC = stretch_at_g(curH, curC, r)
                    assert (curH, curC) == (qH, qC)
                else:
                    raise AssertionError(f"Unknown edge kind {kind}")
            assert not expected_variants
        elif endk == "WHITE_FOUR":
            assert has_four_cols(cols, H, "W"), f"false WHITE_FOUR at {u}"
        elif endk == "PAIR_LEAF":
            assert pair_leaf_full_cone_h16(H, cols), f"false PAIR_LEAF at {u}: {H} {cols}"
        elif endk == "SW_TABLE_CERT":
            assert mode in ("C", "G"), f"unexpected mode {mode} for SW_TABLE_CERT at {u}"
            assert extra, f"missing SW table filename on SW_TABLE_CERT at {u}"
            m_map = tb_map if turn == "B" else tw_map
            assert extra in m_map, f"unknown SW table {extra} for turn={turn} at {u}"
            assert canon_key(H, cols) in m_map[extra], f"missing SW_TABLE_CERT {u} in {extra}"
            sw_refs[extra] += 1
        elif endk == "CERTIFIED_LOCAL_W":
            if not allow_external_localw:
                assert mode == "G", f"unexpected non-G CERTIFIED_LOCAL_W at {u}: {mode}"
            in_cext = (mode, turn, canon_key(H, cols)) in cert_ext
            local_w_hits.append((u, mode, turn, H, cols, extra, in_cext))
        else:
            raise AssertionError(f"Unsupported unverified leaf endk={endk} at {u}: {mode} {turn} {H} {cols}")

    assert len(reachable) == len(states), f"unreachable states: {len(states) - len(reachable)}"
    print("  EndStats:", dict(end_counts))
    print("  RawEndStats:", dict(raw_end_counts))
    allowed_ends = {"NODE", "WHITE_FOUR", "PAIR_LEAF", "SW_TABLE_CERT", "CERTIFIED_LOCAL_W"}
    bad_ends = set(raw_end_counts.keys()) - allowed_ends
    assert not bad_ends, f"Forbidden unverified EndStats kinds present: {sorted(bad_ends)}"
    print("  EdgeStats:", dict(edge_counts))
    if sw_refs:
        print("  Referenced SW tables:", dict(sw_refs))
        for tbl_name in sorted(sw_refs.keys()):
            if tbl_name not in verified_tables:
                verified_tables[tbl_name] = verify_sw_table_closure(Path(table_dir) / tbl_name)
        print(f"  Verified internal SW closure of {len(sw_refs)} referenced table(s)")
    if local_w_hits:
        in_ce = sum(1 for x in local_w_hits if x[6])
        print(f"  CERTIFIED_LOCAL_W hits: total={len(local_w_hits)} (in certExt={in_ce}, external={len(local_w_hits)-in_ce})")
        for hit in local_w_hits:
            if not hit[6]:
                print("    EXTERNAL LOCAL_W:", hit)
        if not allow_external_localw:
            assert in_ce == len(local_w_hits), f"Found {len(local_w_hits) - in_ce} unproved external CERTIFIED_LOCAL_W hits"
    print("  ALL CHECKS PASSED!\n")
    return [(rname, states[rid][:4]) for rname, rid in roots]


def safe_c_to_g_pure_air(H, cols):
    """Multi-step sound C->G gate: empty SW.Allowed OR (zero stone SW options AND ClearG cut strictly above all stones)."""
    if admissible_cuts_c(H, cols) == []:
        return True
    for c in range(6):
        s = "" if cols[c] == "." else cols[c]
        n = len(s)
        for p in range(1, n):
            L = 0
            for y in range(1, p + 2):
                if cval(s, y) != cval(s, y - 2):
                    L = y
            U = H + 3
            for y in range(p + 2, H + 3):
                idv = (y <= H) and (cval(s, y) == cval(s, y - 2))
                if not idv:
                    U = y
                    break
            if U - L >= 4 and L >= 2 and L <= n and cval(s, L) != cval(s, L - 1):
                return False
    maxL = max((0 if x == "." else len(x)) for x in cols)
    return any(is_clear_g(H, cols, r) for r in range(max(3, maxL), H - 2))


def verify_strict_ctog_pure_air(wf):
    states = {}
    edges = []
    with Path(wf).open(encoding="utf-8") as f:
        for line in f:
            parts = line.split()
            if not parts:
                continue
            if parts[0] == "PROOF_STATE":
                nid = int(parts[1])
                mode, turn, H = parts[2], parts[3], int(parts[4])
                cols = tuple("" if x == "." else x for x in parts[5:11])
                states[nid] = (mode, turn, H, cols)
            elif parts[0] == "PROOF_EDGE":
                edges.append((int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]), int(parts[5]), parts[6]))
    ctog_checked = 0
    for u, cm, mv, vr, dst, kind in edges:
        if kind == "CAST_CTOG":
            mode, turn, H, cols = states[u]
            assert safe_c_to_g_pure_air(H, cols), f"CAST_CTOG failed strict pure-air gate at {u}: {H} {cols}"
            ctog_checked += 1
        elif kind == "CTOG":
            mode, turn, H, cols = states[u]
            assert mode == "C", f"CTOG from non-C state {u}"
            ch = "W" if turn == "W" else "B"
            vars_q = variants_c(H, cols, mv - 1, ch)
            item = vars_q[vr]
            qH, qC = item[0], item[1]
            assert safe_c_to_g_pure_air(qH, qC), f"CTOG failed strict pure-air gate at {u}->{dst}: {qH} {qC}"
            ctog_checked += 1
    print(f"  Strict pure-air safeCtoGGate verified on {ctog_checked} CTOG/CAST_CTOG edges in {Path(wf).name}!")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("wdir")
    ap.add_argument("tdir")
    ap.add_argument("cext", nargs="?", default="")
    ap.add_argument("--allow-external-localw", action="store_true")
    ap.add_argument("--allow-partial-roots", action="store_true")
    args = ap.parse_args()

    wpath = Path(args.wdir)
    if wpath.is_file():
        wfs = [wpath]
    else:
        wfs = sorted(wpath.glob("witness_*.txt"))
    assert wfs, f"No witness_*.txt files found in {args.wdir}"

    seen_roots = {}
    verified_tables = {}
    for wf in wfs:
        assert wf.stat().st_size > 0, f"Empty witness file: {wf}"
        vroots = audit_witness(
            wf,
            args.tdir,
            args.cext,
            allow_external_localw=args.allow_external_localw,
            verified_tables=verified_tables,
        )
        verify_strict_ctog_pure_air(wf)
        for rname, rboard in vroots:
            rk = normalize_opening_root_tag(rname)
            if rk is not None:
                assert rboard == EXPECTED_OPENING_ROOTS[rk], (
                    f"Root {rk} board mismatch in {wf}: got {rboard}, expected {EXPECTED_OPENING_ROOTS[rk]}"
                )
                assert rk not in seen_roots, f"Duplicate witness for root {rk} in {wf} (already seen in {seen_roots[rk]})"
                seen_roots[rk] = str(wf)

    if not args.allow_partial_roots:
        missing = sorted(set(EXPECTED_OPENING_ROOTS.keys()) - set(seen_roots.keys()))
        assert not missing, (
            f"Missing required canonical H=8 roots {missing}; verified={sorted(seen_roots.keys())}"
        )
        print(
            f"PRE-LEAN AUDIT PASSED (all 3 H=8 roots {sorted(seen_roots.keys())}, "
            f"{len(verified_tables)} SW tables internally closed; CERTIFIED_LOCAL_W checked "
            f"against whitelist — Lean 4 PureAirCerts.lean & C4W6AllEvenWin.lean are sole TCB)"
        )

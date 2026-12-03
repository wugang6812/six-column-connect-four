# Certificate generators, auditors, and independent solvers

These tools generated and pre-audited the six-column Connect Four proof certificates, and provide an independent check of small-board win/draw/loss values. **None of these tools are part of the trusted computing base (TCB)**: every strategy table, hybrid witness, and PureAir certificate is checked independently by the Lean 4 kernel from the versioned `.lean` sources.

## Independent WDL solvers (`tools/independent_solver/`)

Written independently during the 2026-12-02 external review using only the rules of six-column gravity Connect Four (bitboard alpha-beta search with transposition table, zero shared code with the certificate generators):

- `c4wdl.c` — solves empty $6 \times H$ boards ($H \le 9$).
- `c4wdl2.c` — solves $6 \times H$ boards after an optional 1-based column move sequence (e.g. `14`, `22`, `34`).

Compile and check small boards on Linux/macOS (or MinGW):

```sh
gcc -O2 tools/independent_solver/c4wdl.c -o /tmp/c4wdl
gcc -O2 tools/independent_solver/c4wdl2.c -o /tmp/c4wdl2
/tmp/c4wdl 2          # 6x2: DRAW
/tmp/c4wdl 3          # 6x3: DRAW
/tmp/c4wdl 4          # 6x4: LOSS (second player White wins)
/tmp/c4wdl2 4 14      # 6x4 after [14]: LOSS
/tmp/c4wdl2 4 22      # 6x4 after [22]: LOSS
/tmp/c4wdl2 4 34      # 6x4 after [34]: LOSS
```

Full independent solver runs for $H = 1\text{–}7$ and the three canonical roots at $H = 4, 6, 8$ are recorded in [`receipts/independent_solver_results.txt`](../receipts/independent_solver_results.txt).

## C++ certificate searchers and exporters

Both tools use `<zlib.h>` (`zlib1g-dev` on Debian/Ubuntu):

- `a4air_colclosure_v19_fullcone.cpp` — strict full-cone (`K = h/2 + 16`) column-wise S-W closure solver and constructive $B'$ verifier.
- `hybrid_v19_export_unfolded.cpp` — unified OpenMP hybrid (`G` + `C`) verifier and unfolded witness exporter.

```sh
g++ -std=c++17 -O2 -fopenmp tools/a4air_colclosure_v19_fullcone.cpp -lz -o /tmp/a4air_colclosure
g++ -std=c++17 -O2 -fopenmp tools/hybrid_v19_export_unfolded.cpp -lz -o /tmp/hybrid_export
```

## Python and Lean certificate emitters & pre-Lean auditor

- `gen_fast_hybrid_witness.py` — streams unfolded hybrid witness text files into sharded Lean 4 modules checked by `FastHybridWitness.lean`.
- `gen_pureair_certs.py` — generates sharded PureAir (`Ceiling`, `TallCol`, `FinitePL`) Lean 4 proof modules.
- `verify_unfolded_witness.py` — independent pre-Lean Python auditor checking unfolded hybrid witnesses and S-W table closure.
- `gen_sw_sharded.lean`, `gen_sw_sharded_forced.lean` — Lean 4 helper emitters for sharded S-W table modules.

# 六列四子棋：全偶数高度后手必胜与无顶条带和棋

在 **6 列、任意偶数有限高度 $H = 2m \ge 4$** 的重力四子棋棋盘上，**后手（白方）拥有必胜策略**；当高度 $H = 2$ 时，白方无法强制获胜（和棋）。在有底无顶的 $6 \times \infty$ 无限高条带上，双方均有不败策略（和棋）。

> **仓库范围（`v0.1.0`）**：本仓库用于汇总并长期维护六列四子棋各高度的 Lean 4 形式化证明。`v0.1.0` 正式封存并发布**全偶数有限高度完整刻画定理**（$H = 2m, m \ge 1$）及配套的 **$6 \times \infty$ 无顶条带和棋与有限视界嵌入定理**。奇数有限高度（$H = 7, 9, 11, \dots$）仍在前沿研究中，完成后将通过后续版本合入（`v1.0.0` 预留给全高度统一定理）。

[中文论文 (PDF)](paper/zh/six_columns_even_win_zh.pdf) · [English README](README.md) · [版本 v0.1.0 与证书下载](https://github.com/wugang6812/six-column-connect-four/releases/tag/v0.1.0) · [复现与验证说明](docs/reproduction.md)

## 核心定理

### 1. 全偶数有限高度（`H = 2m`，`m ≥ 1`）

```lean
theorem c4w6_all_even_characterization :
    (¬ SW.WWin false (emptyPos 2)) ∧
    (∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2 * m)))
```

- **$H = 2$ 反驳**：[`Empty6x2Refutation.lean`](lean/Empty6x2Refutation.lean) 通过黑方配对防守证明白方不胜。
- **$H = 4, 6$ 基础情形**：`Generated.W6x4Z.Main` 与 `Generated.W6x6Z.Main` 在 Lean 4 内核中验证空盘白胜。
- **所有偶数高度 $H = 2m \ge 8$**：[`OpeningGlue.lean`](lean/OpeningGlue.lean) 用左右对称性把空盘归约到三个两步典范根（`root14`、`root22`、`root34`），并将 $H = 8$ 锥提升到一切 $2m \ge 8$；三个已封箱的混合/S–W/PureAir/MidCut/Ceiling 见证（`Generated.Witness14.win`、`Generated.Witness22.win`、`Generated.Witness34.win`）无条件关闭全部三个典范根。
- **零外部包依赖**：`lean/lake-manifest.json` 为 `"packages": []`（纯 Lean 4 `v4.34.0-rc2`，不依赖 Mathlib）。五个有限高度顶层定理仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。

[顶层总定理](lean/C4W6AllEvenWin.lean) · [开局对称与提升粘合](lean/OpeningGlue.lean) · [全量端点校验](lean/CheckEndpoints.lean)

### 2. 无顶无限条带（`6 × ∞`）

[`SixColumnsInfinite_PureCore.lean`](lean/SixColumnsInfinite_PureCore.lean) 是零外部导入、零证书的独立 Lean 4 证明，证明 `6 × ∞` 上双方皆可不败（`six_columns_inf_draw`，仅用 `[propext, Quot.sound]`），并证明任意 $k$ 步无限条带必胜策略均可无损嵌入任意满足 $k < H$ 的有限棋盘 `6 × H`（`winForInf_empty_embeds`）。

## 在本机验证

准备 Python 3.11+ 与固定版本的 Lean 4（`leanprover/lean4:v4.34.0-rc2`，提交 `6a10ac8c22beadecabdbb0919c2b50214762f91d`），在仓库根目录按需运行：

```sh
# 1. 冷编译全部 88 个核心模块（Layer 0 理论与检验器、H=2、H=4、开局粘合、6×∞）并核对公理
#    无需下载 Release 大包，也无需 Mathlib
python3 scripts/verify.py core --jobs 2

# 2. 下载 7 个 Release 源码压缩包（共 35.4 MB），逐项校验全部 14,209 个 .lean 源码的 SHA-256、
#    验证依赖 DAG 无环，并执行全量禁用词/元编程扫描（0 禁用命中）
python3 scripts/verify.py sources

# 3. 可选：从源码冷编译核心 + H=6 全部 186 个模块及 ReviewAudit.lean（建议 ≥ 8 GiB 内存）
python3 scripts/verify.py h6 --jobs 2

# 4. 可选：从源码完整冷编译全部 14,209 个项目模块并核对全部端点（无预编译缓存，耗时较长）
python3 scripts/verify.py full --jobs 2
```

与五列仓库不同，六列全闭包编译后的 `.olean` 超过 12.2 GiB，因此 `v0.1.0` 仅在 Release 分发**纯源码归档**（7 个确定性 ZIP，共 35.4 MB）与定稿 PDF。各验证级别的精确范围、离线用法、`--leanchecker` 独立内核重放以及 `v4.1 Review-Hardened` 封箱回执见[复现说明](docs/reproduction.md)。

## 核对数字与审计回执

- **项目模块总数**：**14,209** 个（Git 跟踪 106 个核心/入口模块 + 7 个 Release 源码包内 14,103 个分片模块；其中 14,205 个构成 `C4W6AllEvenWin` 的精确内核导入闭包，另含 `CounterexampleQ20`、`AxiomAudit`、`AxiomAuditAll` 与 `SixColumnsInfinite_PureCore`）。
- **源码扫描**：全部 14,209 个模块去除注释和字符串后，**0 处** `sorry`/`admit`/`native_decide`/`unsafe`/`axiom`/`partial`/`opaque`/`skipKernelTC` 等禁用构造，**0 处** `#eval`。
- **外部复核与独立求解器**：[`receipts/`](receipts/) 保留了 `v4.1 Review-Hardened` 封箱回执、`FinalAxiomsAudit.log`、58 个核心/根模块的官方 `leanchecker` 独立内核重放回执、外部复核报告（[`independent_review_20261202.md`](receipts/independent_review_20261202.md)）及独立 C 求解器对 $H = 1\text{–}7$ 与 $H = 4, 6, 8$ 三个典范根的博弈值复算记录。

中文论文沿用署名 **GPT, Claude, and Gemini**，采用 CC BY 4.0 许可；项目源码、Lean 证明与工具采用 MIT 许可。[引用信息](CITATION.cff) · [一至四列仓库](https://github.com/wugang6812/narrow-connect-four) · [五列仓库](https://github.com/wugang6812/five-column-connect-four)

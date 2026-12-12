# 六列四子棋：全正整数高度完整刻画

在 **6 列、任意正整数有限高度 $H \ge 1$** 的重力四子棋棋盘上，双方最优对弈的精确结果现已全部在 **Lean 4 内核中 100% 无条件形式化完结**（纯 Lean `v4.34.0-rc2`，零外部包依赖，无 Mathlib，全部定理仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`）：

| 棋盘高度 $H$ | 最优结果 | 无条件 Lean 4 定理 |
| --- | --- | --- |
| $H \in \{1, 2, 3, 5\}$ | **严格和棋**（$\neg\mathrm{BWin} \wedge \neg\mathrm{WWin}$） | `SmallDrawsAll`（[`H5Draw.lean`](lean/H5Draw.lean)） |
| 偶数 $H = 2m \ge 4$ | **后手（白方）必胜** | `PairLeaf180.AllEven.c4w6_all_even_characterization`（[`C4W6AllEvenWin.lean`](lean/C4W6AllEvenWin.lean)） |
| 奇数 $H = 2m + 1 \ge 7$ | **先手（黑方）必胜** | `C4W6OddWin.c4w6_all_odd_win_iff_unconditional`（[`C4W6AllOddWinUnconditional.lean`](lean/C4W6AllOddWinUnconditional.lean)） |
| $6 \times \infty$（无顶条带） | **和棋**（已有文献结论，附带零证书证明） | `C4W6Inf.six_columns_inf_draw`（[`SixColumnsInfinite_PureCore.lean`](lean/SixColumnsInfinite_PureCore.lean)） |

> **仓库范围（`v1.0.0`）**：`v1.0.0` 在保留历史版本 `v0.1.0`、`v0.1.1` 不动的前提下，将 **28,768 模块无条件全奇高证明**（与偶高共享 8 个逐字节一致的 Layer 0 模块）与 **25 模块全低高度双向和棋及规则审计证明**（$H \in \{1, 2, 3, 5\}$）完整合入已修补的 **14,209 模块全偶高证明**，构成统一的 **42,994 模块无环依赖图**。当前 `paper/` 与 Release 附件包含定稿中英文偶高双语论文 PDF；奇高/全高度总论文将在后续文档更新中补充。

[中文偶高论文 (PDF)](paper/zh/six_columns_even_win_zh.pdf) · [英文偶高论文 (PDF)](paper/en/six_columns_even_win_en.pdf) · [English README](README.md) · [版本 v1.0.0 与证书下载](https://github.com/wugang6812/six-column-connect-four/releases/tag/v1.0.0) · [复现与验证说明](docs/reproduction.md)

## 核心定理

全部有限高度定理采用同一套物理棋盘与严格和棋语义（`PairLeaf180.SW.Pos`，`false` = 黑先，`true` = 白后，满盘无四连不判胜；等价性与互斥性在 [`lean/RuleAudit.lean`](lean/RuleAudit.lean) 中直接由 Lean 内核证明）：

```lean
-- 1. 全部低高度严格和棋（H ∈ {1, 2, 3, 5}，CI 全量冷编译核验）：
theorem SmallDrawsAll :
    ((¬ BWin false (emptyPos 1)) ∧ (¬ WWin false (emptyPos 1))) ∧
    ((¬ BWin false (emptyPos 2)) ∧ (¬ WWin false (emptyPos 2))) ∧
    ((¬ BWin false (emptyPos 3)) ∧ (¬ WWin false (emptyPos 3))) ∧
    ((¬ BWin false (emptyPos 5)) ∧ (¬ WWin false (emptyPos 5)))

-- 2. 全偶数高度刻画（H = 2m）：
theorem c4w6_all_even_characterization :
    (¬ SW.WWin false (emptyPos 2)) ∧
    (∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2 * m)))

-- 3. 全奇数高度无条件刻画（H = 2m + 1）：
theorem c4w6_all_odd_win_iff_unconditional :
    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m
```

- **低高度 $H \in \{1, 2, 3, 5\}$ 严格和棋**：[`LowDraw.lean`](lean/LowDraw.lean)、[`SmallHeights.lean`](lean/SmallHeights.lean)、[`DefendH5.lean`](lean/DefendH5.lean) 以及 22 模块剪枝 DAG 防守证明 [`H5Draw.lean`](lean/H5Draw.lean) 在同一物理空盘（`Landing.sameEmpty`）上证明双向非胜，彻底消除 $H=5$ 对外部求解器的依赖；结合 `Landing.exclusive`，[`CheckSmallDraws.lean`](lean/CheckSmallDraws.lean) 中的 `c4w6_all_positive_heights_of_even_and_odd` 在 CI 中直接验证完整三值分类拼接逻辑。
- **全偶数高度 $H = 2m \ge 4$ 白方必胜**：`Generated.W6x4Z.Main`（$H=4$）、`Generated.W6x6Z.Main`（$H=6$）与 [`OpeningGlue.lean`](lean/OpeningGlue.lean) 配合三个已封箱的混合/S–W/PureAir/MidCut/Ceiling 见证（`Witness14`、`Witness22`、`Witness34`）无条件关闭所有偶高。
- **全奇数高度 $H = 2m + 1 \ge 7$ 黑方必胜**：[`OddOpeningGlue.lean`](lean/OddOpeningGlue.lean)、[`OddMasterConditional.lean`](lean/OddMasterConditional.lean)、[`Witness233Final.lean`](lean/Witness233Final.lean)、[`Assembly82.lean`](lean/Witness233Center/Pinpoint/FamilyBProd/Assembly82.lean)（82/97 个 Family B 代表）与 `Round3` 控制器（15/97 个 Family B 代表）无条件清零 `PinpointLeaves`，在 [`C4W6AllOddWinUnconditional.lean`](lean/C4W6AllOddWinUnconditional.lean) 闭环。
- **零外部包依赖与底层内核常量图审计**：`lean/lake-manifest.json` 为 `"packages": []`。所有顶层有限高度定理不仅通过 `#print axioms`，还通过 [`scripts/Inspect.lean`](scripts/Inspect.lean) 遍历全内核常量图（奇高 4 个端点共触达 `910,966` 个常量、`28,107` 个项目模块），确认 `unsafeOrPartial = 0` 且原始公理严格限于 `[propext, Classical.choice, Quot.sound]`。

[全偶高总入口](lean/C4W6AllEvenWin.lean) · [全奇高无条件总入口](lean/C4W6AllOddWinUnconditional.lean) · [低高度和棋总入口](lean/H5Draw.lean) · [规则等价性证明](lean/RuleAudit.lean) · [全高度统一端点校验](lean/CheckAllEndpoints.lean)

另注：有底无顶的任意有限宽度条带和棋已有文献结论（Yamaguchi, Tanaka, Yamaguchi, 2014）；仓库附带保留了六列特例的零证书 Lean 证明 [`SixColumnsInfinite_PureCore.lean`](lean/SixColumnsInfinite_PureCore.lean)（`six_columns_inf_draw`，仅用 `[propext, Quot.sound]`）。 [已有研究](https://doi.org/10.1007/978-3-319-09165-5_14)

## 在本机验证

准备 Python 3.11+ 与固定版本的 Lean 4（`leanprover/lean4:v4.34.0-rc2`，提交 `6a10ac8c22beadecabdbb0919c2b50214762f91d`），在仓库根目录按需运行：

```sh
# 1. 零下载冷编译全部 149 个核心模块（Layer 0 理论、H=1,2,3,4,5 完整证明、RuleAudit、
#    开局粘合、奇高核心理论、6×∞）并执行官方 leanchecker 独立内核重放（无需 Mathlib）
python3 scripts/verify.py core --jobs 2 --leanchecker

# 2. 下载全部 16 个 Release 源码包（共 159.8 MB），校验全部 42,994 个源码 SHA-256、
#    验证 42,994 节点导入 DAG 无环，并执行全量禁用词/元编程扫描
python3 scripts/verify.py sources

# 3. 可选：从源码冷编译核心 + H=6 全部 247 个模块（建议 ≥ 8 GiB 内存）
python3 scripts/verify.py h6 --jobs 2

# 4. 可选：按需冷编译全偶、全奇或全高度完整闭包（无预编译缓存，耗时较长）
python3 scripts/verify.py full-even --jobs 2   # 14,209 模块（全偶 + 6×∞）
python3 scripts/verify.py full-odd  --jobs 2   # 28,768 模块 + SmallDrawsAll + RuleAudit
python3 scripts/verify.py full      --jobs 2   # 全部 42,994 模块（全正整数高度完整证明）
```

由于全量编译后的 `.olean` 闭包超过 92 GiB（偶高约 12.3 GiB + 奇高约 79.9 GiB），`v1.0.0` 在 Release 中仅分发**纯源码确定性压缩包**（16 个 ZIP，共 159.8 MB）及双语偶高论文 PDF。各验证模式的精确范围、离线验证、`scripts/Inspect.lean` 与审计回执边界见[复现说明](docs/reproduction.md)与 [`receipts/v100_audit_summary.md`](receipts/v100_audit_summary.md)。

## 核对数字与审计回执

- **项目模块总数**：**42,994** 个（Git 跟踪 `174` 个核心/入口/低高度模块 + 16 个 Release 源码包内 `42,820` 个分片模块；其中偶高 `14,209`、奇高独有 `28,760`、与偶高逐字节共享 `8`、低高度和棋与规则审计 `25`）。
- **源码扫描与透明例外**：全部 `42,994` 个项目模块与 `7` 个审计脚本（共 `43,001` 份源码）去除注释与字符串后，**0 处** `#eval`、**0 处**未审计禁用构造；唯一一处 SHA-256 锁定例外为 `Witness233Core/FamilyBD0LowBand.lean` 中仅供 elaboration 阶段遍历 `Lean.Expr` 的战术辅助函数 `partial def lbCollect`，已由 `Inspect.lean` 证实与全部定理内核证明项完全不可达（`unsafeOrPartial = 0`）。
- **审计回执**：[`receipts/`](receipts/) 归档了奇高无条件落地回执（[`v100_odd_unconditional_receipt.json`](receipts/v100_odd_unconditional_receipt.json)）、低高度和棋与 `H=5` 重放回执（[`v100_small_draws_receipt.json`](receipts/v100_small_draws_receipt.json)）、总审计摘要（[`v100_audit_summary.md`](receipts/v100_audit_summary.md)），以及偶高 `v4.1 Review-Hardened` 封箱回执与独立 C 求解器复算记录。

论文沿用署名 **GPT, Claude, and Gemini**，采用 CC BY 4.0 许可；项目源码、Lean 证明与工具采用 MIT 许可。[引用信息](CITATION.cff) · [一至四列仓库](https://github.com/wugang6812/narrow-connect-four) · [五列仓库](https://github.com/wugang6812/five-column-connect-four)

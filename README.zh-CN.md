# 六列四子棋：全正整数高度完整刻画

在 **6 列、任意正整数有限高度 $H \ge 1$** 的重力四子棋棋盘上，双方最优对弈的精确结果已全部在 **Lean 4 内核中完成无条件形式化**（纯 Lean `v4.34.0-rc2`，零外部包依赖，无 Mathlib，全部有限高度分类定理仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`）：

| 棋盘高度 $H$ | 最优结果 | 无条件 Lean 4 定理 |
| --- | --- | --- |
| $H \in \{1, 2, 3, 5\}$ | **严格和棋**（$\neg\mathrm{BWin} \wedge \neg\mathrm{WWin}$） | `SmallDrawsAll`（[`H5Draw.lean`](lean/H5Draw.lean)） |
| 偶数 $H = 2m \ge 4$ | **后手（白方）必胜** | `PairLeaf180.AllEven.c4w6_all_even_characterization`（[`C4W6AllEvenWin.lean`](lean/C4W6AllEvenWin.lean)） |
| 奇数 $H = 2m + 1 \ge 7$ | **先手（黑方）必胜** | `C4W6OddWin.c4w6_all_odd_win_iff_unconditional`（[`C4W6AllOddWinUnconditional.lean`](lean/C4W6AllOddWinUnconditional.lean)） |
| $6 \times \infty$（无顶条带） | **和棋**（已有文献结论，附带零证书证明） | `C4W6Inf.six_columns_inf_draw`（[`SixColumnsInfinite_PureCore.lean`](lean/SixColumnsInfinite_PureCore.lean)） |

## `v2.0.0` 纯理论全面重写亮点

`v2.0.0` 彻底淘汰了 `v1.2.0` 的全部旧策略表、混合表、PureAir 与 Round-3 庞大证书树，以**零旧策略表、零禁用词例外**的纯理论重写取而代之，同时完全保持所有对外公开定理签名不变：

| 对比指标 | `v1.2.0` | `v2.0.0` | 压缩倍数 |
| --- | ---: | ---: | ---: |
| 项目唯一 Lean 模块总数 | 42,994 | **1,878** | **22.9×** |
| 全偶高证明（$6\times 2m$，全部 $m \ge 1$） | 14,006 模块（356.2 MiB 源码 / 12.00 GiB `.olean`） | **28 个 `TheoryEven/*` + 1 入口（3.66 MiB / 62.97 MiB `.olean`，100% 入 Git 并由 CI 冷编！）** | **483× 模块 / 97× 源码 / 195× `.olean`** |
| 全奇高证明（$6\times(2m+1)$，全部 $m \ge 0$） | 28,768 模块（74.38 GiB `.olean`） | **1,782 个奇高分片 + 核心（0.953 GiB 奇高 `.olean`）** | **16.1× 分片 / 78× `.olean`** |
| 全正高度 + $6\times\infty$ `.olean` 总体积 | 86.38 GiB | **1.262 GiB** | **68.5×** |
| Release 源码压缩包 | 16 个 ZIP（42,820 文件，154.09 MiB） | **4 个 ZIP（1,782 文件，19.45 MiB）** | **体积 7.92× / 文件数 24.0×** |
| 内核可达常量数（`Inspect.lean`） | 910,966（仅奇高 4 端点） | **225,989**（全高度 7 个统一端点合计） | **>4.0×** |
| 词法禁用词扫描审计例外 | 1 项（`partial def lbCollect`） | **0 项**（0 禁用词、0 `#eval`、0 元编程词） | **零例外** |

尤其值得强调：**全部偶数高度（$H = 2m, m \ge 1$）**、全部低高度和棋（$H \in \{1, 2, 3, 5\}$）、`RuleAudit` 与 $6 \times \infty$ 现已全部直接纳入 Git 仓库（`95` 个核心模块），**无需下载任何 Release 压缩包，每次 GitHub Actions CI 均从零缓存冷编译并用 `leanchecker` 独立重放验收**。

**[《六列四子棋的完整分类（第二版）》（中文 PDF）](paper/zh/six_columns_complete_zh.pdf)** · 40 页（[LaTeX 源码](paper/zh/six_columns_complete_zh.tex)） · **[English Version 2 PDF](paper/en/six_columns_complete_en.pdf)** · 50 页（[LaTeX source](paper/en/six_columns_complete_en.tex)），2026 年 12 月 16 日

副标题：*配对、投影与中央塔：对所有高度的 Lean 4 证明*。中英文第二版完整论述了 `v2.0.0` 纯理论重写体系（低高度和棋、28 模块全偶高符号证明、四条奇高中央塔支线与内核审计）。**`v2.1.0`** 正式上线双语第二版 PDF 与单文件 LaTeX 源码，全部 `1,878` 个 Lean 模块与 `4` 个源码压缩包与 `v2.0.0` 逐字节保持一致。第一版（`v1.0.0`–`v1.2.0`）双语论文仍完整保留于 [`v1.2.0`](https://github.com/wugang6812/six-column-connect-four/tree/v1.2.0/paper)。

[正式版 v2.1.0 与证书下载](https://github.com/wugang6812/six-column-connect-four/releases/tag/v2.1.0) · [v2.0.0 审计总表](receipts/v200_audit_summary.md) · [复现与验证说明](docs/reproduction.md) · [English README](README.md) · [CI 记录](https://github.com/wugang6812/six-column-connect-four/actions/workflows/check.yml) · [v2.0.0 CI](https://github.com/wugang6812/six-column-connect-four/actions/runs/49852170609) · [历史版本 v1.2.0](https://github.com/wugang6812/six-column-connect-four/releases/tag/v1.2.0)

## 核心定理

全部有限高度定理采用同一套物理棋盘与严格和棋语义（`PairLeaf180.SW.Pos`，`false` = 黑先，`true` = 白后，满盘无四连不判胜；等价性与互斥性在 [`lean/RuleAudit.lean`](lean/RuleAudit.lean) 中直接由 Lean 内核证明）：

```lean
-- 1. 全部低高度严格和棋（H ∈ {1, 2, 3, 5}，CI 全量冷编译核验）：
theorem SmallDrawsAll :
    ((¬ BWin false (emptyPos 1)) ∧ (¬ WWin false (emptyPos 1))) ∧
    ((¬ BWin false (emptyPos 2)) ∧ (¬ WWin false (emptyPos 2))) ∧
    ((¬ BWin false (emptyPos 3)) ∧ (¬ WWin false (emptyPos 3))) ∧
    ((¬ BWin false (emptyPos 5)) ∧ (¬ WWin false (emptyPos 5)))

-- 2. 全偶数高度刻画（H = 2m，现已 100% 在 CI 中从零冷编译）：
theorem c4w6_all_even_characterization :
    (¬ SW.WWin false (emptyPos 2)) ∧
    (∀ m : Nat, 2 ≤ m → SW.WWin false (emptyPos (2 * m)))

-- 3. 全奇数高度无条件刻画（H = 2m + 1）：
theorem c4w6_all_odd_win_iff_unconditional :
    ∀ m : Nat, BWin false (emptyPos (2 * m + 1)) ↔ 3 ≤ m
```

- **低高度 $H \in \{1, 2, 3, 5\}$ 严格和棋**：[`LowDraw.lean`](lean/LowDraw.lean)、[`SmallHeights.lean`](lean/SmallHeights.lean)、[`DefendH5.lean`](lean/DefendH5.lean) 以及 22 模块剪枝 DAG 防守证明 [`H5Draw.lean`](lean/H5Draw.lean) 在同一物理空盘（`Landing.sameEmpty`）上证明双向非胜。
- **全偶数高度 $H = 2m \ge 4$ 白方必胜**：28 个 `TheoryEven/` 模块以符号活动塔归纳（`Climb`、`Long23`、`Towers`）、延迟换相（`CentreSwitch`）、带时序交换与借列保护（`Timed`、`LocalPlans`）及偶高投影（`Projection`、`ProjectBook`）统一关闭全部偶高（总计 `47,123` 条存储记录，较 `v1.2.0` 的 `2,361,425` 条压缩 `50.1×`），由 [`C4W6AllEvenWin.lean`](lean/C4W6AllEvenWin.lean) 导出。
- **全奇数高度 $H = 2m + 1 \ge 7$ 黑方必胜**：[`C4W6AllOddWinUnconditional.lean`](lean/C4W6AllOddWinUnconditional.lean) 汇合四条纯理论独立支线（开局与屋顶 `Mission`、`S(3)/W4/W1` 高塔与固定前缀交接、左二出口 `TailW2`、右翼双脊梯与锚点 `TailRight`），以 `1,782` 个奇高模块无条件闭环，完全不依赖任何旧版策略表。
- **内核审计**：`scripts/Inspect.lean` 从 [`CheckAllEndpoints.lean`](lean/CheckAllEndpoints.lean) 的全部 7 个统一端点遍历内核原始常量图，总计触及 `225,989` 个内核常量、`1,834` 个项目模块，`unsafeOrPartial = 0`、`opaque = 0`，源码与 `.olean` 的 `3,431` 条本地导入边逐条一致（`0` 差异），原始公理严格为 `[propext, Classical.choice, Quot.sound]`。详见 [`receipts/v200_audit_summary.md`](receipts/v200_audit_summary.md)。

[全偶高总入口](lean/C4W6AllEvenWin.lean) · [全奇高无条件总入口](lean/C4W6AllOddWinUnconditional.lean) · [低高度和棋总入口](lean/H5Draw.lean) · [规则等价性证明](lean/RuleAudit.lean) · [全高度统一端点校验](lean/CheckAllEndpoints.lean)

另注：有底无顶的任意有限宽度条带和棋已有文献结论（Yamaguchi, Tanaka, Yamaguchi, 2014）；仓库附带保留了六列特例的零证书 Lean 证明 [`SixColumnsInfinite_PureCore.lean`](lean/SixColumnsInfinite_PureCore.lean)（`six_columns_inf_draw`，仅用 `[propext, Quot.sound]`）。[已有研究](https://doi.org/10.1007/978-3-319-09165-5_14)

## 在本机验证

准备 Python 3.11+ 与固定版本的 Lean 4（`leanprover/lean4:v4.34.0-rc2`，提交 `6a10ac8c22beadecabdbb0919c2b50214762f91d`），在仓库根目录按需运行：

```sh
# 1. 零下载冷编译全部 95 个核心 + 全偶高模块（覆盖全部偶数高度 H=2m、H=1,2,3,5 完整和棋、
#    RuleAudit、奇高底座与 6×∞）并执行 12 项独立 leanchecker 重放（无需 Mathlib）
python3 scripts/verify.py core --jobs 2 --leanchecker

# 2. 下载全部 4 个奇高 Release 源码包（共 19.45 MiB），校验全部 1,878 个源码 SHA-256、
#    验证 1,878 节点导入 DAG 与 Lean 官方解析器导入头，并执行全量零例外词法扫描
python3 scripts/verify.py sources --check-headers

# 3. 可选：仅冷编译全偶高 + 6×∞ 闭包（38 个模块，零下载）
python3 scripts/verify.py full-even --jobs 2 --leanchecker

# 4. 可选：从零源码冷编译全奇高或全正整数高度完整闭包（无预编译缓存）
python3 scripts/verify.py full-odd --jobs 2 --leanchecker  # 1,848 模块（全奇高 + 低高度和棋 + 规则审计）
python3 scripts/verify.py full     --jobs 2 --leanchecker  # 全部 1,878 模块（全正高度 H >= 1 + 6×∞）
```

## 核对数字与模块构成（`v2.0.0` / `v2.1.0`）

- **项目模块总数**：**1,878** 个（Git 直接跟踪 `96` 个核心/全偶高/入口模块 + `4` 个 Release 奇高源码包内 `1,782` 个分片模块，合计 `3,431` 条本地导入边、无环 DAG）：
  - `lean/`（Git 跟踪）：`96` 模块（`6.44 MiB`），其中 `95` 个核心+全偶高模块由 CI 每次冷编译验收；
  - `c4w6-odd-opening-source.zip`：`522` 模块（`5.59 MiB`）；
  - `c4w6-odd-tower-w1-w4-source.zip`：`648` 模块（`7.93 MiB`）；
  - `c4w6-odd-w2-source.zip`：`254` 模块（`2.03 MiB`）；
  - `c4w6-odd-w5-w6-source.zip`：`358` 模块（`3.89 MiB`）。
- **零例外源码扫描**：覆盖全部 `1,878` 个项目模块与 `5` 个审计脚本（共 `1,883` 个 `.lean` 文件），`0` 禁用构造、`0` `#eval`、`0` 审计例外、`0` 元编程关键词。
- **审计回执**：[`receipts/v200_audit_summary.md`](receipts/v200_audit_summary.md) 与 [`receipts/THEORY_V2_LEDGER.json`](receipts/THEORY_V2_LEDGER.json) 记录 `v2.0.0` 全量指标；`v1.0.0`–`v1.2.0` 历史审计回执与独立 C 求解器复算记录继续完整归档在 [`receipts/`](receipts/) 中。

论文沿用署名 **GPT, Claude, and Gemini**，采用 CC BY 4.0 许可；项目源码、Lean 证明与工具采用 MIT 许可。[引用信息](CITATION.cff) · [一至四列仓库](https://github.com/wugang6812/narrow-connect-four) · [五列仓库](https://github.com/wugang6812/five-column-connect-four)

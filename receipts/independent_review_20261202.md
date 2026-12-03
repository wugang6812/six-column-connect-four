# 六列四子棋全偶高定理 · 最终封顶复核报告

复核人：Claude（独立复核会话） · 日期：2026-12-02 · 对象：总库 v4 `ALL-EVEN SEALED`（`PairLeaf180.AllEven.c4w6_all_even_characterization`）

## 结论

没有发现影响定理的问题。

- 顶层定理的陈述与语义正确：它确实表示"宽 6、高 2m（m ≥ 2）的棋盘上后手（白方）必胜，高 2 时白方不胜"。
- 冻结内核、开局粘合、H = 2 与 H = 4 的证明、顶层组装逻辑已在第二台机器上从源码重新通过 Lean 内核检查；H = 6 证书重跑了 64 个分片中的 24 个，全部通过。
- 三个根见证的结论以你们的构建回执为准；回执彼此一致，见证根节点由内核对照冻结定义确认。
- 一个与项目代码无关的独立求解器复算了宽 6、高 1–7 的博弈值，以及三个根在高 4、6、8 上的取值，全部与定理和 Tromp 的公开数据一致。

## 一、独立完成的检查

复核环境：2 核、内存上限 6 GiB 的 Linux 容器；`leanprover/lean4:v4.34.0-rc2`（commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`），与回执一致。

| 项目 | 方法 | 结果 |
| --- | --- | --- |
| 文件完整性 | 对照 `PROVENANCE_AND_SHA256SUMS.txt` 核对下载的文件：Layer 0 的 28 个条目、`C4W6AllEvenWin.lean`、`00_map.md`、W6x4Z/W6x6Z 归档、Root14/Root22/Root34 的见证与归档 | 全部一致 |
| 顶层定理文件 | 逐字阅读冻结原版（SHA-256 `aec63b5a…`） | 与声明一致；只做组装 |
| 规则定义 | 阅读 `GapTransport`、`MoveTransferBPrime`、`SpecSanity` 中的 `Axis/Pos/Free/play/Four/Live/WWin/emptyPos` | 语义正确；横线与斜线用自然数加法，不会绕回 |
| Layer 0 | 从源码 `lake build` | 18 个模块通过（约 2 分钟）；`opening_all_even_of_roots` 只依赖三条标准公理 |
| H = 2 | 从源码编译 `Empty6x2Refutation` | 通过；`[propext, Quot.sound]` |
| H = 4 | 从源码编译 `Generated.W6x4Z`（7 个文件） | `GenH4.h4_empty_win` 通过；三条标准公理 |
| H = 6 | 从源码编译 `Generated.W6x6Z`（98 个文件，64 个检查分片） | 64 个检查分片中 24 个（K36–K63 中的 24 个）重新通过；其余受这台机器内存（每片约 2.5–2.8 GB）与时间所限未跑完，6 次被系统因内存不足中止，没有分片检查失败 |
| 顶层组装 | `ReviewAuditH4.review_conditional_h6`：H = 6 与三个根定理作为假设，重做 `C4W6AllEvenWin` 的组装 | 通过；三条标准公理 |
| 见证与冻结定义的对应 | 阅读 Witness22 `Opening.lean`、Witness34 `W10OpeningBody.lean` | 根节点棋盘由内核对照 `root22G 8`、`root34G 8` 确认 |
| Root34 组装 | 阅读 `Generated_Witness34_Main.lean`、`Witness34Conditional.Main`、`Root168Sealed.Main`、`Pivot12Sealed.Main`、`W5Parent10` | 类型首尾相接，最终定理无剩余假设 |
| 源码扫描 | `scan_tokens2.py`：147 个可得源文件（Layer 0、Witness14、Witness22 全部 67 个、Root34 手写包），去注释与字符串后按词边界匹配 | 无禁用构造；元编程只有 `addAlias` 别名、表文本 `elab`、`addDecl` 数据定义三类，均不绕过内核 |
| 公理回执 | 阅读 `FinalAxiomsAudit.log`、Root34 四份内核回执、Witness22 回执 | 全部只含三条标准公理 |
| 独立求解器 | `c4wdl.c`/`c4wdl2.c`（位棋盘 + α-β + 置换表），只用规则本身 | 见 `solver_results.txt` |

独立求解器结果摘要（黑方先行）：

| 高度 | 空棋盘 | Root14 | Root22 | Root34 | Tromp |
| --- | --- | --- | --- | --- | --- |
| 2 | 和棋 | | | | 未列 |
| 3 | 和棋 | | | | 未列 |
| 4 | 白胜 | 白胜 | 白胜 | 白胜 | 后手胜 |
| 5 | 和棋 | | | | 和棋 |
| 6 | 白胜 | 白胜 | 白胜 | 白胜 | 后手胜 |
| 7 | 先手胜 | | | | 先手胜 |
| 8 | 白胜（由三个根与镜像推出） | 白胜（37.4 亿节点） | 白胜（19.2 亿节点） | 白胜（6.9 亿节点） | 后手胜 |

## 二、依赖回执、没有重做的部分

- 三个根见证及其 S–W 表包的内核编译（数千个模块）：以 .olean 哈希、编译日志与 `#print axioms` 回执为准。
- Root14 表的门 1：表文件 22 MiB，超过本次复核环境的文件传输上限。门 1 不在可信基里，不影响结论。
- `C4W6AllEvenWin.olean` 与 `FinalAxiomsAudit` 的重新生成（依赖上一项）。顺带确认：`C4W6AllEvenWin.log` 为 0 字节是正常的，该文件没有 `#print`/`#check` 命令，清单中它的哈希正是空文件的 SHA-256（`e3b0c442…`）。

## 三、发现的问题（都不影响定理）

1. `Layer2/Root22_已封死入Lean内核/README_Root22_SEALED.md` 把 Root22 记作 `B 8 . B . W . .`（"白先第 4 列，黑应第 2 列"）。见证文件 `witness_root8_22.txt` 的根状态是 `G B 8 . BW . . . . NODE`，Lean 定义是 `root22 h = openingPos h 1 1`（黑第 2 列、白叠在同一列）。以内核检查的定义为准，README 需要改正。
2. Root34 封存包 `part2_pivot12_sealed_W11_W14.tar.gz` 里的 `W13/W13_SUMMARY.md` 仍写着 "OPEN AT KERNEL GATE"（W13 中途状态，已被 W14 取代），建议在包内注明。
3. 红线 3 的禁用词表不含元编程构造（`run_cmd`、`modifyEnv`、`addDecl`、`elab`）。可得源码中的用法都已确认无害，但全库 19,468 个文件只能由全量扫描确认。附上的 `scan_tokens2.py` 可以直接在本地跑全库，并列出每一处元编程。
4. `opening_all_even_of_roots` 的 `_even` 参数没有被使用：粘合本身不需要偶数假设，偶数性由三个根见证承担。不是错误，只是文档描述时应说清楚。

## 四、建议

1. 用 `lean4checker` 重放 `C4W6AllEvenWin` 的整个导入闭包（Lean 导入 .olean 时不重新检查，这是对 .olean 可信性最直接的检验）。
2. 在一台干净机器上从源码全量重建一次，最好由没有参与构建的人操作。
3. 在本地对全库运行 `scan_tokens2.py`，把元编程用法纳入红线（白名单方式）。
4. 修正上面两处文档。

## 五、本目录文件

| 文件 | 内容 |
| --- | --- |
| `REVIEW_REPORT_20261202.md` | 本报告 |
| `ReviewAudit.lean` / `ReviewAuditH4.lean` | 复核用的组装检查（三个根作为假设；H4 版另把 H = 6 作为假设） |
| `review_workspace_lakefile.lean` | 复核工作区的 lakefile（冻结 Layer 0 + 基础情形 + 审计文件） |
| `layer0_build.log`、`h4_sequential_build.log`、`review_audit_h4_build.log`、`h6_partial_build.log` | 构建输出（H = 6 为部分重跑的原始日志） |
| `scan_tokens2.py`、`token_scan2.txt` | 源码扫描脚本与结果 |
| `c4wdl.c`、`c4wdl2.c`、`solver_results.txt` | 独立求解器源码与全部输出 |

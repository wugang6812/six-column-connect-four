import Lake
open Lake DSL

package c4w6_pairleaf_180 where

@[default_target]
lean_lib PairLeaf180 where
  roots := #[`C4W6AllEvenWin, `H5Draw, `RuleAudit, `SixColumnsInfinite_PureCore, `OddOpeningGlue]

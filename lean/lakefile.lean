import Lake
open Lake DSL

package c4w6_pairleaf_180 where

@[default_target]
lean_lib PairLeaf180 where
  roots := #[`TightClipping, `CounterexampleQ20, `ShapeLattice, `AirMonotonicity, `ClippingTheorem, `GlobalStretch,
    `GapTransport, `MoveTransferBPrime, `PairLeafEncoding, `TheoremSWComplete, `AxiomAuditAll,
    `SpecSanity, `OpeningGlue, `SWTableChecker, `HybridLeafLemmas, `HybridSoundness]

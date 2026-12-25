import Lean.Util.CollectAxioms
import BernoulliLinearAlgebra
import CrossoverArcPhysicalEndpoints
import CrossoverArcPoissonEndpointWeakReturn
import EllipticLaw
import ExpandedPaper
import NHBandPoisson
import PeriodicBands
import PoissonRectangles
import PoissonTableBounds
import PropositionFourSix

/-!
Project-wide audit for the standalone release. Run from the project root
with `lake env lean CheckProject.lean` after building all five libraries.
Inspect the constants actually loaded from each project's modules, including
private theorems, definitions and generated declarations. Inspect the full
axiom dependencies, including those reached through external libraries.
The minimum module counts prevent an incomplete import from passing.
-/

open Lean

set_option maxHeartbeats 80000000 in
run_cmd do
  let env ← getEnv
  let circle : Array Name := #[
    `ColumnDensityTheorems,
    `CrossoverArcAbsoluteCalibration,
    `CrossoverArcCalibratedWindowPair,
    `CrossoverArcClosedCoreRestriction,
    `CrossoverArcDiskVariance,
    `CrossoverArcLogarithmicPairLimit,
    `CrossoverArcMarkedPalmCalibration,
    `CrossoverArcMarkedSeparationCalibration,
    `CrossoverArcPalmLocationCalibration,
    `CrossoverArcPartitionCoreRestriction,
    `CrossoverArcPathTestCalibration,
    `CrossoverArcPhysicalEndpoints,
    `CrossoverArcPoissonBalancedTransport,
    `CrossoverArcPoissonCombinedIntensity,
    `CrossoverArcPoissonDiskRate,
    `CrossoverArcPoissonEndpointWeakReturn,
    `CrossoverArcPoissonIntensityMoments,
    `CrossoverArcPoissonRestriction,
    `CrossoverArcPoissonShiftedFullRingEndpoint,
    `CrossoverArcPoissonTransport,
    `CrossoverArcPoissonTransportIntensity,
    `CrossoverArcRectangleRestriction,
    `CrossoverArcRectangleTraceMass,
    `CrossoverArcRestrictionMarkedBounds,
    `CrossoverArcRimCalibration,
    `CrossoverArcRimTrace,
    `CrossoverArcRotatedWindowLimit,
    `CrossoverArcScaledRootMass,
    `CrossoverArcShortWindowDiscard,
    `CrossoverArcSpatialCalibration,
    `CrossoverArcStepMarkRestriction,
    `CrossoverArcWindowCircleCalibration,
    `CrossoverArcWindowMassLimit,
    `CrossoverBulkDiskCalibration,
    `CrossoverBulkDiskMoments,
    `CrossoverBulkMovingWindow,
    `CrossoverBulkWindowLimit,
    `CrossoverCenterDiskFactorialMoments,
    `CrossoverCenterIntensityCalibration,
    `CrossoverCenterLargeDisks,
    `CrossoverCenterPalmJensen,
    `CrossoverCountBulkFinite,
    `CrossoverCountBulkMean,
    `CrossoverCountFiniteTime,
    `CrossoverCountInterpolation,
    `CrossoverCountUniform,
    `CrossoverFiniteTimeInterpolation,
    `CrossoverPoissonCountEndpoint,
    `ExpandedBorelCounts,
    `ExpandedBorelLaplace,
    `ExpandedBorelLaplaceApprox,
    `ExpandedBorelLaplaceError,
    `ExpandedBorelLaplaceTransfer,
    `ExpandedBorelSite,
    `ExpandedBorelTransport,
    `ExpandedCriticalDensity,
    `ExpandedDefinition19,
    `ExpandedCrossover,
    `ExpandedMovingCounts,
    `ExpandedMovingLaplace,
    `ExpandedMovingLaplaceError,
    `ExpandedMovingLaplaceTransfer,
    `ExpandedMovingLift,
    `ExpandedMovingProcess,
    `ExpandedMovingSite,
    `ExpandedMovingTransport,
    `ExpandedPaper,
    `ExpandedPartitionCounts,
    `ExpandedPartitionHits,
    `ExpandedPartitionLaplace,
    `ExpandedPartitionMatching,
    `ExpandedPartitionPoisson,
    `ExpandedPartitionSite,
    `ExpandedPartitionWindows,
    `ExpandedPhysicalLimit,
    `ExpandedPhysicalWindows,
    `ExpandedPhysicalWindowsDisk,
    `ExpandedPoisson,
    `ExpandedRegionReadout,
    `GaussianDiffusePotential,
    `PoissonAtOrigin,
    `PoissonColumnLaws,
    `PoissonColumnReduction,
    `PoissonColumnTails,
    `PoissonColumnTheorems,
    `PoissonCountContinuity,
    `PoissonDerivativeTheorems,
    `PoissonDirectionalTheorems,
    `PoissonExpanded,
    `PoissonExpandedCounts,
    `PoissonFullRange,
    `PoissonInterpolation,
    `PoissonLemmaSeven,
    `PoissonLogTheorems,
    `PoissonMomentTheorems,
    `PoissonPathRatioTheorems,
    `PoissonPrefactorTheorems,
    `PoissonRatioTheorems,
    `PoissonRectangles,
    `PoissonSectionSix,
    `PoissonSiteLimit,
    `PoissonTableBounds,
    `PoissonThreeColumns,
    `PoissonTypicalTheorems,
    `PoissonUniform,
    `PoissonWithCircularLower,
    `PropositionFourSix,
    `ReferenceRingCircularLaw,
    `ReferenceRingRadialTail]
  let mut modules : Nat := 0
  let mut main : Nat := 0
  let mut ancillary : Nat := 0
  let mut support : Nat := 0
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut privateThms : Nat := 0
  let mut found : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`NHBandPoisson).isPrefixOf m then
      main := main + 1
    else if [`PeriodicBands,`EllipticLaw,`BernoulliLinearAlgebra].any (·.isPrefixOf m) then
      support := support + 1
    else if circle.contains m then
      ancillary := ancillary + 1
    else
      continue
    modules := modules + 1
    for n in env.header.moduleData[i]!.constNames do
      let some info := env.checked.get.find? n
        | throwError "Declaration {n} missing from {m}"
      total := total + 1
      if let .thmInfo _ := info then
        thms := thms + 1
        if isPrivateName n then privateThms := privateThms + 1
      let axs ← collectAxioms n
      for ax in axs do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{m} declaration {n} depends on unexpected axiom {ax}"
        found := found.insert ax
  logInfo m!"Loaded {modules} project modules ({main} main, {ancillary} secondary, {support} bundled dependency)."
  logInfo m!"Checked {total} declarations, including {thms} theorems ({privateThms} private)."
  logInfo m!"Union of axiom dependencies is {found.toList}."
  unless main ≥ 8966 ∧ ancillary = circle.size ∧ support ≥ 2036 do
    throwError "The release audit did not import every project module"
  unless privateThms > 0 do
    throwError "No private theorems were inspected"

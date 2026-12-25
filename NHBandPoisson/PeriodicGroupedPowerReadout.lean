module

public import NHBandPoisson.PeriodicFullPowerReadout
public import NHBandPoisson.GroupedPowerMomentWeights

/-! Several power orders at one rank use the same spherical block
shares. We retain their covariance with the actual mass-dependent weights. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W L k d : ℕ}

def rankPowerWeights (p : I → ℕ) (g : I → Fin k) (m : Fin k → Fin d → ℝ) : I → Fin d → ℝ :=
  fun i ↦ unitBlockPowerWeights (p i) (m (g i))

omit [Fintype I] [DecidableEq I] in
theorem measurable_rankPowerWeights (p : I → ℕ) (g : I → Fin k) :
    Measurable (rankPowerWeights (d := d) p g) :=
  Measurable.of_eval fun i ↦ (measurable_unitBlockPowerWeights (p i)).comp (measurable_pi_apply (g i))

omit [Fintype I] [DecidableEq I] in
theorem sum_rankPowerWeights_sq (p : I → ℕ) (g : I → Fin k) (m : Fin k → Fin d → ℝ)
    (i : I) {b : Fin d} (hb : m (g i) b ≠ 0) :
    (∑ j, (rankPowerWeights p g m i j) ^ 2) = 1 :=
  sum_unitBlockPowerWeights_sq (p i) (m (g i)) hb

variable [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]
local notation "Index" => Fin (Fintype.card (Site (W + 1) L))

def periodicRankNeighborhoodPowerCovariance
    (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Index) (radius : ℕ) (x : FullAnchorInput (W + 1) L) : GaussianCovarianceCone I :=
  groupedPowerMomentCovariance p g (rankPowerWeights p g (fullRankNeighborhoodMasses left s z r radius x))

theorem measurable_periodicRankNeighborhoodPowerCovariance
    (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Index) (radius : ℕ) :
    Measurable (periodicRankNeighborhoodPowerCovariance p g left s z r radius) :=
  measurable_groupedPowerMomentCovariance p g
    ((measurable_rankPowerWeights p g).comp (measurable_fullRankNeighborhoodMasses left s z r radius))

def periodicRankFullPowerMasses (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Index) (x : FullAnchorInput (W + 1) L) (i : Fin k) : Fin L → ℝ :=
  markedBlockMass (fullRankSelectedEigenpair left s z r x i).2

theorem measurable_periodicRankFullPowerMasses (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) :
    Measurable (periodicRankFullPowerMasses left s z r) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun b ↦
    (continuous_markedBlockMass b).measurable.comp
      (measurable_snd.comp (measurable_fullRankSelectedEigenpair left s z r i))

theorem periodicRankFullPowerMasses_unitary (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (U : BlockUnitaryFamily (W + 1) L) (x : FullAnchorInput (W + 1) L) :
    periodicRankFullPowerMasses left s z r (unitaryFamilyAnchorInput U x) =
      periodicRankFullPowerMasses left s z r x :=
  funext fun i ↦ funext fun b ↦ fullRankSelectedEigenpair_blockMass_unitary left s z r U x i b

def periodicRankFullPowerCovariance (p : I → ℕ) (g : I → Fin k)
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (x : FullAnchorInput (W + 1) L) : GaussianCovarianceCone I :=
  groupedPowerMomentCovariance p g (rankPowerWeights p g (periodicRankFullPowerMasses left s z r x))

theorem measurable_periodicRankFullPowerCovariance (p : I → ℕ) (g : I → Fin k)
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) :
    Measurable (periodicRankFullPowerCovariance p g left s z r) :=
  measurable_groupedPowerMomentCovariance p g
    ((measurable_rankPowerWeights p g).comp (measurable_periodicRankFullPowerMasses left s z r))

def periodicGroupedNeighborhoodPowerObservation {X : Type*} (R : FullAnchorInput (W + 1) L → X)
    (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Index) (radius : ℕ) (x : FullAnchorInput (W + 1) L) : X × EuclideanSpace ℝ I :=
  coordinateWeightedProfileReadout Prod.fst
    (fun a : X × (Fin k → Fin (2 * radius + 1) → ℝ) ↦ groupedPowerWeights g (rankPowerWeights p g a.2))
    (centeredSphericalPowerMomentFluctuation p W)
    ((R x, fullRankNeighborhoodMasses left s z r radius x), fullRankNeighborhoodShares left s z r radius x)

theorem measurable_periodicGroupedNeighborhoodPowerObservation {X : Type*} [MeasurableSpace X]
    {R : FullAnchorInput (W + 1) L → X} (hR : Measurable R)
    (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) (radius : ℕ) :
    Measurable (periodicGroupedNeighborhoodPowerObservation R p g left s z r radius) :=
  (measurable_coordinateWeightedProfileReadout measurable_fst
    (measurable_groupedPowerWeights g ((measurable_rankPowerWeights p g).comp measurable_snd))
    (continuous_centeredSphericalPowerMomentFluctuation p W).measurable).comp
    ((hR.prodMk (measurable_fullRankNeighborhoodMasses left s z r radius)).prodMk
      (measurable_fullRankNeighborhoodShares left s z r radius))

theorem periodicGroupedNeighborhoodPowerObservation_apply {X : Type*} (R : FullAnchorInput (W + 1) L → X)
    (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Index) (radius : ℕ) (x : FullAnchorInput (W + 1) L) (i : I) :
    (periodicGroupedNeighborhoodPowerObservation R p g left s z r radius x).2 i =
      ∑ j, unitBlockPowerWeights (p i) (fullRankNeighborhoodMasses left s z r radius x (g i)) j *
        centeredSphericalPowerCoordinate W (p i) (fullRankNeighborhoodShares left s z r radius x (g i, j)) :=
  coordinateWeightedProductSum_grouped_apply _ _ _ _ _

def periodicGroupedFullPowerObservation {X : Type*} (R : FullAnchorInput (W + 1) L → X)
    (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Index) (x : FullAnchorInput (W + 1) L) : X × EuclideanSpace ℝ I :=
  (R x, WithLp.toLp 2 fun i ↦
    markedSitePowerMomentVector p W (fullRankSelectedEigenpair left s z r x (g i)).2 i)

theorem measurable_periodicGroupedFullPowerObservation {X : Type*} [MeasurableSpace X]
    {R : FullAnchorInput (W + 1) L → X} (hR : Measurable R)
    (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) :
    Measurable (periodicGroupedFullPowerObservation R p g left s z r) := by
  apply hR.prodMk
  apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
  exact Measurable.of_eval fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp (measurable_markedSitePowerMomentVector p W)).comp
      (measurable_snd.comp (measurable_fullRankSelectedEigenpair left s z r (g i)))

end NHBandPoisson

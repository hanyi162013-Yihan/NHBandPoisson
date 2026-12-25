module

public import NHBandPoisson.EigenlineSiteWeightedBlockLimit
public import NHBandPoisson.PeriodicGroupedPowerReadout

/-! A finite collection of block scores can use distinct mass powers
and be assigned to any of the sampled spectral ranks. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {I J G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype G] [DecidableEq G]

def groupedScoreCovariance (K : GaussianCovarianceCone I) (g : I → G) (w : I → J → ℝ) :
    GaussianCovarianceCone I :=
  profileGaussianCovariance K.val K.property (groupedPowerWeights g w)

theorem groupedScoreCovariance_apply (K : GaussianCovarianceCone I) (g : I → G) (w : I → J → ℝ) (i j : I) :
    (groupedScoreCovariance K g w).val i j =
      if g i = g j then K.val i j * ∑ b, w i b * w j b else 0 := by
  change K.val i j * (∑ b, groupedPowerWeights g w i b * groupedPowerWeights g w j b) = _
  rw [sum_groupedPowerWeights_mul]
  split <;> simp

theorem measurable_groupedScoreCovariance {A : Type*} [MeasurableSpace A]
    (K : GaussianCovarianceCone I) (g : I → G) {w : A → I → J → ℝ} (hw : Measurable w) :
    Measurable (fun x ↦ groupedScoreCovariance K g (w x)) :=
  measurable_profileGaussianCovariance K.val K.property (measurable_groupedPowerWeights g hw)

variable {W L k : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]
local notation "Index" => Fin (Fintype.card (Site (W + 1) L))

def periodicRankNeighborhoodScoreCovariance (K : GaussianCovarianceCone I) (e : I → ℕ)
    (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Index) (radius : ℕ) (x : FullAnchorInput (W + 1) L) : GaussianCovarianceCone I :=
  groupedScoreCovariance K g (rankPowerWeights e g (fullRankNeighborhoodMasses left s z r radius x))

theorem measurable_periodicRankNeighborhoodScoreCovariance (K : GaussianCovarianceCone I) (e : I → ℕ)
    (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) (radius : ℕ) :
    Measurable (periodicRankNeighborhoodScoreCovariance K e g left s z r radius) :=
  measurable_groupedScoreCovariance K g
    ((measurable_rankPowerWeights e g).comp (measurable_fullRankNeighborhoodMasses left s z r radius))

def periodicRankFullScoreCovariance (K : GaussianCovarianceCone I) (e : I → ℕ) (g : I → Fin k)
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (x : FullAnchorInput (W + 1) L) : GaussianCovarianceCone I :=
  groupedScoreCovariance K g (rankPowerWeights e g (periodicRankFullPowerMasses left s z r x))

theorem measurable_periodicRankFullScoreCovariance (K : GaussianCovarianceCone I) (e : I → ℕ)
    (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) :
    Measurable (periodicRankFullScoreCovariance K e g left s z r) :=
  measurable_groupedScoreCovariance K g
    ((measurable_rankPowerWeights e g).comp (measurable_periodicRankFullPowerMasses left s z r))

omit [Fintype I] [DecidableEq I] in
def periodicGroupedNeighborhoodScoreObservation {X : Type*} (R : FullAnchorInput (W + 1) L → X)
    (e : I → ℕ) (g : I → Fin k) (F : (Fin (W + 1) → ℝ) → EuclideanSpace ℝ I)
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) (radius : ℕ)
    (x : FullAnchorInput (W + 1) L) : X × EuclideanSpace ℝ I :=
  coordinateWeightedProfileReadout Prod.fst
    (fun a : X × (Fin k → Fin (2 * radius + 1) → ℝ) ↦ groupedPowerWeights g (rankPowerWeights e g a.2)) F
    ((R x, fullRankNeighborhoodMasses left s z r radius x), fullRankNeighborhoodShares left s z r radius x)

omit [DecidableEq I] in
theorem measurable_periodicGroupedNeighborhoodScoreObservation {X : Type*} [MeasurableSpace X]
    {R : FullAnchorInput (W + 1) L → X} (hR : Measurable R)
    (e : I → ℕ) (g : I → Fin k) {F : (Fin (W + 1) → ℝ) → EuclideanSpace ℝ I} (hF : Measurable F)
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) (radius : ℕ) :
    Measurable (periodicGroupedNeighborhoodScoreObservation R e g F left s z r radius) :=
  (measurable_coordinateWeightedProfileReadout measurable_fst
    (measurable_groupedPowerWeights g ((measurable_rankPowerWeights e g).comp measurable_snd)) hF).comp
    ((hR.prodMk (measurable_fullRankNeighborhoodMasses left s z r radius)).prodMk
      (measurable_fullRankNeighborhoodShares left s z r radius))

omit [DecidableEq I] in
theorem periodicGroupedNeighborhoodScoreObservation_apply {X : Type*} (R : FullAnchorInput (W + 1) L → X)
    (e : I → ℕ) (g : I → Fin k) (F : (Fin (W + 1) → ℝ) → EuclideanSpace ℝ I)
    (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Index) (radius : ℕ) (x : FullAnchorInput (W + 1) L) (i : I) :
    (periodicGroupedNeighborhoodScoreObservation R e g F left s z r radius x).2 i =
      ∑ j, unitBlockPowerWeights (e i) (fullRankNeighborhoodMasses left s z r radius x (g i)) j *
        F (fullRankNeighborhoodShares left s z r radius x (g i, j)) i :=
  coordinateWeightedProductSum_grouped_apply _ _ _ _ _

omit [Fintype I] [DecidableEq I] in
def periodicGroupedFullScoreObservation {X : Type*} (R : FullAnchorInput (W + 1) L → X)
    (e : I → ℕ) (g : I → Fin k) (F : (Fin (W + 1) → ℝ) → EuclideanSpace ℝ I)
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) (x : FullAnchorInput (W + 1) L) :
    X × EuclideanSpace ℝ I :=
  (R x, WithLp.toLp 2 fun i ↦
    markedSiteWeightedBlockReadout e F (fullRankSelectedEigenpair left s z r x (g i)).2 i)

omit [DecidableEq I] in
theorem measurable_periodicGroupedFullScoreObservation {X : Type*} [MeasurableSpace X]
    {R : FullAnchorInput (W + 1) L → X} (hR : Measurable R)
    (e : I → ℕ) (g : I → Fin k) {F : (Fin (W + 1) → ℝ) → EuclideanSpace ℝ I} (hF : Measurable F)
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) :
    Measurable (periodicGroupedFullScoreObservation R e g F left s z r) := by
  apply hR.prodMk
  apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
  exact Measurable.of_eval fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp (measurable_markedSiteWeightedBlockReadout e hF)).comp
      (measurable_snd.comp (measurable_fullRankSelectedEigenpair left s z r (g i)))

end NHBandPoisson

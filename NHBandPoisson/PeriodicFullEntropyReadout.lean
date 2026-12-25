module

public import NHBandPoisson.PeriodicNeighborhoodEntropyLimit
public import NHBandPoisson.PeriodicGroupedPowerTruncation

/-! A small omitted block mass controls the whole-eigenline entropy
readout with the same normalization as the retained cyclic collar. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem abs_sphericalEntropyDeficitMean_le (n : ℕ) :
    |sphericalEntropyDeficitMean n| ≤ 1 + (((n + 1 : ℕ) : ℝ)) ^ 2 := by
  rw [← integral_sphericalEntropyDeficit n]
  have hI := (memLp_sphericalEntropyDeficit_two n).integrable one_le_two
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _ : Fin (n + 1) → ℝ, 1 + (((n + 1 : ℕ) : ℝ)) ^ 2 ∂sphericalCoordinateShareLaw (n + 1) := by
      apply integral_mono_ae hI.abs (integrable_const _)
      filter_upwards [ae_all_iff.mpr (fun j : Fin (n + 1) ↦ ae_sphericalCoordinateShareLaw_mem_unitInterval j)]
        with u hu
      exact abs_sphericalEntropyDeficit_le u (Nat.succ_pos n) hu
    _ = _ := by simp

theorem abs_centeredSphericalEntropyFluctuation_le (n : ℕ) (u : Fin (n + 1) → ℝ)
    (hU : ∀ j, u j ∈ Icc (0 : ℝ) 1) :
    |centeredSphericalEntropyFluctuation n u| ≤ 4 * (((n + 1 : ℕ) : ℝ)) ^ 3 := by
  let w := (((n + 1 : ℕ) : ℝ))
  have hw : 1 ≤ w := by dsimp [w]; exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hW : 0 ≤ w := zero_le_one.trans hw
  have hR : Real.sqrt w ≤ w := by
    rw [Real.sqrt_le_iff]
    exact ⟨hW, by nlinarith [mul_nonneg hW (sub_nonneg.mpr hw)]⟩
  unfold centeredSphericalEntropyFluctuation
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ w * ((1 + w ^ 2) + (1 + w ^ 2)) := mul_le_mul hR
      ((abs_sub _ _).trans (add_le_add (abs_sphericalEntropyDeficit_le u (Nat.succ_pos n) hU)
        (abs_sphericalEntropyDeficitMean_le n))) (abs_nonneg _) hW
    _ ≤ 4 * w ^ 3 := by nlinarith [mul_nonneg hW (sub_nonneg.mpr (one_le_pow₀ (n := 2) hw))]

variable {W L k : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]
local notation "Index" => Fin (Fintype.card (Site (W + 1) L))

def periodicRankFullEntropyObservation (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (p : FullAnchorInput (W + 1) L) : SampledAnchorProfileJointObservation × (Fin k → ℝ) :=
  (periodicSampledAnchorProfileJointObservation s z p,
    fun i ↦ centeredMarkedSiteEntropyFluctuation W (fullRankSelectedEigenpair left s z r p i).2)

theorem measurable_periodicRankFullEntropyObservation (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Index) : Measurable (periodicRankFullEntropyObservation left s z r) :=
  (measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
    (Measurable.of_eval fun i ↦ (measurable_centeredMarkedSiteEntropyFluctuation W).comp
      (measurable_snd.comp (measurable_fullRankSelectedEigenpair left s z r i)))

theorem abs_periodicRankEntropy_sub_neighborhood_le
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (p : FullAnchorInput (W + 1) L) (i : Fin k) {radius : ℕ} (hRadius : 2 * radius + 1 ≤ L)
    {v : BandVector (W + 1) L} (hv : totalMass v = 1) (hPos : ∀ b, 0 < blockMass v b)
    (hP : (fullRankSelectedEigenpair left s z r p i).2 = lineProjector v)
    (hMax : IsBlockMassMaximizer (blockMass v) ((readFullRankAnchorSubfamily left s z r p).2 i))
    {η : ℝ} (hTail : 1 - η ≤
      ∑ b ∈ cyclicBlockBall ((readFullRankAnchorSubfamily left s z r p).2 i) radius, blockMass v b) :
    |(periodicRankFullEntropyObservation left s z r p).2 i -
      (periodicRankNeighborhoodEntropyObservation left s z r radius p).2 i| ≤
      4 * (((W + 1 : ℕ) : ℝ)) ^ 3 * η * ((L : ℝ) + (L : ℝ) ^ 2) := by
  let c := (readFullRankAnchorSubfamily left s z r p).2 i
  let S := cyclicBlockBall c radius
  let P := (fullRankSelectedEigenpair left s z r p i).2
  let m := blockMass v
  let f b := centeredSphericalEntropyFluctuation W (eigenlineCoordinateShares P b)
  have hFull : (periodicRankFullEntropyObservation left s z r p).2 i =
      (∑ b, m b * f b) / Real.sqrt (∑ b, m b ^ 2) := by
    have hM b : markedBlockMass P b = m b := by
      rw [show P = lineProjector v from hP, markedBlockMass_lineProjector]
    change (∑ b, unitBlockPowerWeights 1 (markedBlockMass P) b * f b) = _
    simp only [unitBlockPowerWeights, pow_one, hM, div_mul_eq_mul_div, ← Finset.sum_div]
  have hPart : (periodicRankNeighborhoodEntropyObservation left s z r radius p).2 i =
      (∑ b ∈ S, m b * f b) / Real.sqrt (∑ b ∈ S, m b ^ 2) := by
    have hMass (j : Fin (2 * radius + 1)) :
        fullRankNeighborhoodMasses left s z r radius p i j = m (cyclicBlockBallIndex c radius j) := by
      unfold fullRankNeighborhoodMasses
      rw [hP, markedBlockMass_lineProjector]
      rfl
    have hShares (j : Fin (2 * radius + 1)) :
        fullRankNeighborhoodShares left s z r radius p (i, j) =
          eigenlineCoordinateShares P (cyclicBlockBallIndex c radius j) := rfl
    change weightedProductSum (unitBlockPowerWeights 1 (fullRankNeighborhoodMasses left s z r radius p i))
      (centeredSphericalEntropyFluctuation W) (fun j ↦ fullRankNeighborhoodShares left s z r radius p (i, j)) = _
    simp only [weightedProductSum, unitBlockPowerWeights, pow_one, hMass, hShares, div_mul_eq_mul_div, ← Finset.sum_div]
    change (∑ j, (fun b ↦ m b * f b) (cyclicBlockBallIndex c radius j)) /
      Real.sqrt (∑ j, (fun b ↦ m b ^ 2) (cyclicBlockBallIndex c radius j)) = _
    rw [sum_cyclicBlockBallIndex c hRadius (fun b ↦ m b * f b),
      sum_cyclicBlockBallIndex c hRadius (fun b ↦ m b ^ 2)]
  have hf b : |f b| ≤ 4 * (((W + 1 : ℕ) : ℝ)) ^ 3 := by
    apply abs_centeredSphericalEntropyFluctuation_le
    intro j
    unfold eigenlineCoordinateShares
    rw [show P = lineProjector v from hP, lineProjector_apply_diag, markedBlockMass_lineProjector]
    exact ⟨div_nonneg (sq_nonneg _) (hPos b).le, (div_le_one (hPos b)).mpr
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v (b, j)‖) (Finset.mem_univ j))⟩
  have hIn : c ∈ S := mem_cyclicBlockBall.mpr (by rw [cyclicBlockDistance_self]; exact Nat.zero_le _)
  obtain ⟨_, hOmitted, hR⟩ := massPowerTruncation_bounds (j := 1) (fun b ↦ (hPos b).le) hv hMax S hIn
    hTail one_ne_zero
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  simp only [pow_one] at hOmitted hR
  rw [hFull, hPart]
  have h := abs_normalizedWeightedSum_sub_finset_le m f S (fun b ↦ (hPos b).le) hv.le
    hf (by positivity) hOmitted (one_div_pos.mpr hL) hR
  convert h using 2
  field_simp

end NHBandPoisson

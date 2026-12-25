module

public import NHBandPoisson.PeriodicNeighborhoodPowerMomentLimit
public import NHBandPoisson.PeriodicFullParticipationReadout

/-! A small omitted block mass changes the normalized site power
fluctuation by a deterministic error controlled by the power order. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem sphericalPowerMoment_mem_Icc (n k : ℕ) (u : Fin (n + 1) → ℝ)
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) :
    sphericalPowerMoment k u ∈ Set.Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) ^ k) := by
  let w : ℝ := ((n + 1 : ℕ) : ℝ)
  have hw : 0 < w := by positivity
  change 0 ≤ (∑ j, (w * u j) ^ k) / w ∧ (∑ j, (w * u j) ^ k) / w ≤ w ^ k
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ pow_nonneg (mul_nonneg hw.le (hu j).1) _) hw.le,
    (div_le_iff₀ hw).mpr ?_⟩
  calc
    _ ≤ ∑ _ : Fin (n + 1), w ^ k := Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (mul_nonneg hw.le (hu j).1) (by nlinarith [(hu j).2]) _
    _ = w ^ k * w := by simp [w, mul_comm]

theorem sphericalPowerMomentMean_mem_Icc (n k : ℕ) :
    sphericalPowerMomentMean n k ∈ Set.Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) ^ k) := by
  have h := (ae_all_iff.mpr fun j : Fin (n + 1) ↦ ae_sphericalCoordinateShareLaw_mem_unitInterval j).mono
    (fun u hu ↦ sphericalPowerMoment_mem_Icc n k u hu)
  rw [← integral_sphericalPowerMoment n k]
  refine ⟨integral_nonneg_of_ae (h.mono fun _ hu ↦ hu.1), ?_⟩
  simpa only [integral_const, probReal_univ, one_smul] using integral_mono_ae
    (integrable_sphericalPowerMoment n k) (integrable_const _) (h.mono fun _ hu ↦ hu.2)

theorem abs_centeredSphericalPowerCoordinate_le (n k : ℕ) (u : Fin (n + 1) → ℝ)
    (h₀ : ∀ j, 0 ≤ u j) (h₁ : ∀ j, u j ≤ 1) :
    |centeredSphericalPowerCoordinate n k u| ≤ 2 * (((n + 1 : ℕ) : ℝ)) ^ (k + 1) := by
  let w : ℝ := ((n + 1 : ℕ) : ℝ)
  have hw : 1 ≤ w := by
    dsimp [w]
    exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hR : Real.sqrt w ≤ w := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ w by positivity)]⟩
  have hU := sphericalPowerMoment_mem_Icc n k u fun j ↦ ⟨h₀ j, h₁ j⟩
  have hM := sphericalPowerMomentMean_mem_Icc n k
  unfold centeredSphericalPowerCoordinate
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ w * (w ^ k + w ^ k) := mul_le_mul hR ((abs_sub _ _).trans
      (by rw [abs_of_nonneg hU.1, abs_of_nonneg hM.1]; exact add_le_add hU.2 hM.2))
      (abs_nonneg _) (by positivity)
    _ = _ := by change w * (w ^ k + w ^ k) = 2 * w ^ (k + 1); rw [pow_succ]; ring

variable {W L k : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]

def periodicRankFullPowerObservation
    (p : Fin k → ℕ) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site (W + 1) L)))
    (x : FullAnchorInput (W + 1) L) : SampledAnchorProfileJointObservation × EuclideanSpace ℝ (Fin k) :=
  (periodicSampledAnchorProfileJointObservation s z x, WithLp.toLp 2 fun i ↦
    let P := (fullRankSelectedEigenpair left s z r x i).2
    ∑ b, unitBlockPowerWeights (p i) (markedBlockMass P) b *
      centeredSphericalPowerCoordinate W (p i) (eigenlineCoordinateShares P b))

theorem measurable_periodicRankFullPowerObservation
    (p : Fin k → ℕ) (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site (W + 1) L))) :
    Measurable (periodicRankFullPowerObservation p left s z r) := by
  apply (measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  let F := markedSitePowerMomentVector (L := L) p W
  have hF : Measurable (fun P : BandMatrix (W + 1) L ↦ F P i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).measurable.comp (measurable_markedSitePowerMomentVector p W)
  exact hF.comp (measurable_snd.comp (measurable_fullRankSelectedEigenpair left s z r i))

theorem abs_periodicRankPower_sub_neighborhood_le
    (p : Fin k → ℕ) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site (W + 1) L)))
    (x : FullAnchorInput (W + 1) L) (i : Fin k) (hPower : p i ≠ 0) {radius : ℕ} (hRadius : 2 * radius + 1 ≤ L)
    {v : BandVector (W + 1) L} (hv : totalMass v = 1) (hPos : ∀ b, 0 < blockMass v b)
    (hP : (fullRankSelectedEigenpair left s z r x i).2 = lineProjector v)
    (hMax : IsBlockMassMaximizer (blockMass v) ((readFullRankAnchorSubfamily left s z r x).2 i))
    {η : ℝ} (hTail : 1 - η ≤ ∑ b ∈ cyclicBlockBall ((readFullRankAnchorSubfamily left s z r x).2 i) radius,
      blockMass v b) :
    |(periodicRankFullPowerObservation p left s z r x).2 i -
      (periodicRankNeighborhoodPowerObservation p left s z r radius x).2 i| ≤
      2 * (((W + 1 : ℕ) : ℝ)) ^ (p i + 1) * η * ((L : ℝ) ^ (p i) + (L : ℝ) ^ (2 * p i)) := by
  let c := (readFullRankAnchorSubfamily left s z r x).2 i
  let S := cyclicBlockBall c radius
  let P := (fullRankSelectedEigenpair left s z r x i).2
  let f b := centeredSphericalPowerCoordinate W (p i) (eigenlineCoordinateShares P b)
  have hFull : (periodicRankFullPowerObservation p left s z r x).2 i =
      (∑ b, blockMass v b ^ (p i) * f b) / Real.sqrt (∑ b, (blockMass v b ^ (p i)) ^ 2) := by
    have hM b : markedBlockMass P b = blockMass v b := by
      rw [show P = lineProjector v from hP, markedBlockMass_lineProjector]
    change (∑ b, unitBlockPowerWeights (p i) (markedBlockMass P) b * f b) = _
    simp only [unitBlockPowerWeights, hM, div_mul_eq_mul_div, ← Finset.sum_div]
  have hPart : (periodicRankNeighborhoodPowerObservation p left s z r radius x).2 i =
      (∑ b ∈ S, blockMass v b ^ (p i) * f b) / Real.sqrt (∑ b ∈ S, (blockMass v b ^ (p i)) ^ 2) := by
    have hMass (j : Fin (2 * radius + 1)) :
        fullRankNeighborhoodMasses left s z r radius x i j = blockMass v (cyclicBlockBallIndex c radius j) := by
      unfold fullRankNeighborhoodMasses
      rw [hP, markedBlockMass_lineProjector]
      rfl
    have hShares (j : Fin (2 * radius + 1)) :
        fullRankNeighborhoodShares left s z r radius x (i, j) =
          eigenlineCoordinateShares P (cyclicBlockBallIndex c radius j) := rfl
    rw [periodicRankNeighborhoodPowerObservation_apply]
    simp only [unitBlockPowerWeights, hMass, hShares, div_mul_eq_mul_div, ← Finset.sum_div]
    change (∑ j, (fun b ↦ blockMass v b ^ (p i) * f b) (cyclicBlockBallIndex c radius j)) /
      Real.sqrt (∑ j, (fun b ↦ (blockMass v b ^ (p i)) ^ 2) (cyclicBlockBallIndex c radius j)) = _
    rw [sum_cyclicBlockBallIndex c hRadius (fun b ↦ blockMass v b ^ (p i) * f b),
      sum_cyclicBlockBallIndex c hRadius (fun b ↦ (blockMass v b ^ (p i)) ^ 2)]
  have hf b : |f b| ≤ 2 * (((W + 1 : ℕ) : ℝ)) ^ (p i + 1) := by
    apply abs_centeredSphericalPowerCoordinate_le
    · intro j
      unfold eigenlineCoordinateShares
      rw [show P = lineProjector v from hP, lineProjector_apply_diag, markedBlockMass_lineProjector]
      exact div_nonneg (sq_nonneg _) (hPos b).le
    · intro j
      unfold eigenlineCoordinateShares
      rw [show P = lineProjector v from hP, lineProjector_apply_diag, markedBlockMass_lineProjector,
        div_le_one (hPos b)]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v (b, j)‖) (Finset.mem_univ j)
  have hOut : ∑ b ∈ Finset.univ \ S, blockMass v b ≤ η := by
    have hSum : (∑ b ∈ Finset.univ \ S, blockMass v b) + ∑ b ∈ S, blockMass v b = 1 :=
      (Finset.sum_sdiff (Finset.subset_univ S)).trans hv
    change 1 - η ≤ ∑ b ∈ S, blockMass v b at hTail
    linarith
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hc : 1 / (L : ℝ) ≤ blockMass v c := by
    rw [div_le_iff₀ hL]
    calc
      1 = ∑ b, blockMass v b := hv.symm
      _ ≤ ∑ _ : Fin L, blockMass v c := Finset.sum_le_sum fun b _ ↦ hMax b
      _ = _ := by simp [mul_comm]
  have hIn : c ∈ S := mem_cyclicBlockBall.mpr (by rw [cyclicBlockDistance_self]; exact Nat.zero_le _)
  have hR : 1 / (L : ℝ) ^ (p i) ≤ Real.sqrt (∑ b ∈ S, (blockMass v b ^ (p i)) ^ 2) := by
    calc
      _ = (1 / (L : ℝ)) ^ (p i) := by rw [div_pow, one_pow]
      _ ≤ blockMass v c ^ (p i) := pow_le_pow_left₀ (by positivity) hc _
      _ = Real.sqrt ((blockMass v c ^ (p i)) ^ 2) := (Real.sqrt_sq (pow_nonneg (hPos c).le _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ ↦ sq_nonneg (blockMass v b ^ (p i))) hIn)
  have hPow b : blockMass v b ^ (p i) ≤ blockMass v b := by
    have hMass : blockMass v b ≤ 1 := (Finset.single_le_sum
      (fun j _ ↦ (hPos j).le) (Finset.mem_univ b)).trans_eq hv
    exact pow_le_of_le_one (hPos b).le hMass hPower
  have hNorm : (∑ b, blockMass v b ^ (p i)) ≤ 1 :=
    (Finset.sum_le_sum fun b _ ↦ hPow b).trans_eq hv
  have hRest : (∑ b ∈ Finset.univ \ S, blockMass v b ^ (p i)) ≤ η :=
    (Finset.sum_le_sum fun b _ ↦ hPow b).trans hOut
  rw [hFull, hPart]
  have h := abs_normalizedWeightedSum_sub_finset_le (fun b ↦ blockMass v b ^ (p i)) f S
    (fun b ↦ pow_nonneg (hPos b).le _) hNorm hf (by positivity) hRest (by positivity) hR
  convert h using 2
  field_simp
  ring

end NHBandPoisson

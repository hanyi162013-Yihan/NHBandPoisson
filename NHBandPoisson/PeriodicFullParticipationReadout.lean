module

public import NHBandPoisson.PeriodicNeighborhoodParticipationReadout
public import NHBandPoisson.TruncatedParticipationWeightError

/-! Readout of the full eigenline participation and its comparison with
the corresponding readout on a cyclic block ball. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace NHBandPoisson

variable {W L k : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

def periodicRankFullParticipationObservation [NeZero (Fintype.card (Site (W + 1) L))]
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site (W + 1) L)))
    (p : FullAnchorInput (W + 1) L) : SampledAnchorProfileJointObservation × (Fin k → ℝ) :=
  (periodicSampledAnchorProfileJointObservation s z p,
    fun i ↦ centeredMarkedSiteParticipation W (fullRankSelectedEigenpair left s z r p i).2)

theorem measurable_periodicRankFullParticipationObservation [NeZero (Fintype.card (Site (W + 1) L))]
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site (W + 1) L))) :
    Measurable (periodicRankFullParticipationObservation left s z r) :=
  (measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
    (Measurable.of_eval fun i ↦ (measurable_centeredMarkedSiteParticipation W).comp
      (measurable_snd.comp (measurable_fullRankSelectedEigenpair left s z r i)))

theorem sum_cyclicBlockBallIndex (c : Fin L) {r : ℕ} (hr : 2 * r + 1 ≤ L) (f : Fin L → ℝ) :
    (∑ j, f (cyclicBlockBallIndex c r j)) = ∑ b ∈ cyclicBlockBall c r, f b := by
  have hImage : Finset.univ.image (cyclicBlockBallIndex c r) = cyclicBlockBall c r := by
    ext b
    change b ∈ _ ↔ b ∈ (cyclicBlockBall c r : Set (Fin L))
    rw [← range_cyclicBlockBallIndex]
    simp
  rw [← hImage, Finset.sum_image]
  exact fun _ _ _ _ h ↦ injective_cyclicBlockBallIndex c hr h

theorem abs_centeredSphericalParticipation_le (n : ℕ) (u : Fin (n + 1) → ℝ)
    (h₀ : ∀ j, 0 ≤ u j) (h₁ : ∀ j, u j ≤ 1) :
    |centeredSphericalParticipation n u| ≤ 3 * ((n : ℝ) + 1) ^ 3 := by
  let w := (n : ℝ) + 1
  have hw : 1 ≤ w := by dsimp [w]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR : Real.sqrt w ≤ w := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ w by positivity)]⟩
  have hU : ∑ j, u j ^ 2 ≤ w := by
    calc
      _ ≤ ∑ _ : Fin (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by nlinarith [mul_nonneg (h₀ j) (sub_nonneg.mpr (h₁ j))]
      _ = _ := by simp [w]
  have hm : 2 * w / ((n : ℝ) + 2) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by dsimp [w]; linarith)
  have hIPR : 0 ≤ normalizedBlockShareIPR u := by unfold normalizedBlockShareIPR; positivity
  have hIPR' : normalizedBlockShareIPR u ≤ w ^ 2 := by
    unfold normalizedBlockShareIPR
    simp only [Nat.cast_add, Nat.cast_one]
    change w * ∑ j, u j ^ 2 ≤ w ^ 2
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hU (by positivity)
  unfold centeredSphericalParticipation
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ w * (w ^ 2 + 2) := by
      apply mul_le_mul hR _ (abs_nonneg _) (by positivity)
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg hIPR, abs_of_nonneg (show 0 ≤ 2 * w / ((n : ℝ) + 2) by positivity)]
        exact add_le_add hIPR' hm)
    _ ≤ 3 * w ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ w * (w + 1) by positivity)]

theorem centeredMarkedParticipation_eq_normalized_sum (n : ℕ) (P : BandMatrix (n + 1) L)
    (hPos : ∀ b, 0 < markedBlockMass P b) :
    centeredMarkedSiteParticipation n P =
      (∑ b, markedBlockMass P b ^ 2 * centeredSphericalParticipation n (eigenlineCoordinateShares P b)) /
        Real.sqrt (∑ b, markedBlockMass P b ^ 4) := by
  have hSum : (∑ b, markedBlockMass P b ^ 2) ≠ 0 := (lt_of_lt_of_le (sq_pos_of_pos (hPos 0))
    (Finset.single_le_sum (fun b _ ↦ sq_nonneg (markedBlockMass P b)) (Finset.mem_univ 0))).ne'
  rw [centeredMarkedSiteParticipation_eq_readShares n P fun b ↦ (hPos b).ne',
    centeredSiteToBlockParticipation_eq_weightedProductSum n _ hSum]
  simp only [weightedProductSum, unitSquaredMassWeights, div_mul_eq_mul_div, Finset.sum_div]

theorem abs_periodicRankParticipation_sub_neighborhood_le [NeZero (Fintype.card (Site (W + 1) L))]
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site (W + 1) L)))
    (p : FullAnchorInput (W + 1) L) (i : Fin k) {radius : ℕ} (hRadius : 2 * radius + 1 ≤ L)
    {v : BandVector (W + 1) L} (hv : totalMass v = 1) (hPos : ∀ b, 0 < blockMass v b)
    (hP : (fullRankSelectedEigenpair left s z r p i).2 = lineProjector v)
    (hMax : IsBlockMassMaximizer (blockMass v) ((readFullRankAnchorSubfamily left s z r p).2 i))
    {η : ℝ} (hTail : 1 - η ≤ ∑ b ∈ cyclicBlockBall ((readFullRankAnchorSubfamily left s z r p).2 i) radius,
      blockMass v b) :
    |(periodicRankFullParticipationObservation left s z r p).2 i -
      (periodicRankNeighborhoodParticipationObservation left s z r radius p).2 i| ≤
      3 * ((W : ℝ) + 1) ^ 3 * η * ((L : ℝ) ^ 2 + (L : ℝ) ^ 4) := by
  let c := (readFullRankAnchorSubfamily left s z r p).2 i
  let S := cyclicBlockBall c radius
  let P := (fullRankSelectedEigenpair left s z r p i).2
  let f b := centeredSphericalParticipation W (eigenlineCoordinateShares P b)
  have hFull : (periodicRankFullParticipationObservation left s z r p).2 i =
      (∑ b, blockMass v b ^ 2 * f b) / Real.sqrt (∑ b, blockMass v b ^ 4) := by
    change centeredMarkedSiteParticipation W P = _
    have hM b : markedBlockMass P b = blockMass v b := by rw [show P = lineProjector v from hP, markedBlockMass_lineProjector]
    rw [centeredMarkedParticipation_eq_normalized_sum _ _ (fun b ↦ (hM b).symm ▸ hPos b)]
    simp only [f, hM]
  have hPart : (periodicRankNeighborhoodParticipationObservation left s z r radius p).2 i =
      (∑ b ∈ S, blockMass v b ^ 2 * f b) / Real.sqrt (∑ b ∈ S, blockMass v b ^ 4) := by
    have hMass (j : Fin (2 * radius + 1)) :
        fullRankNeighborhoodMasses left s z r radius p i j = blockMass v (cyclicBlockBallIndex c radius j) := by
      unfold fullRankNeighborhoodMasses
      rw [hP, markedBlockMass_lineProjector]
      rfl
    have hShares (j : Fin (2 * radius + 1)) :
        fullRankNeighborhoodShares left s z r radius p (i, j) =
          eigenlineCoordinateShares P (cyclicBlockBallIndex c radius j) := rfl
    change weightedProductSum (unitSquaredMassWeights (fullRankNeighborhoodMasses left s z r radius p i))
      (centeredSphericalParticipation W) (fun j ↦ fullRankNeighborhoodShares left s z r radius p (i, j)) = _
    simp only [weightedProductSum, unitSquaredMassWeights, hMass, hShares, div_mul_eq_mul_div,
      ← Finset.sum_div]
    change (∑ j, (fun b ↦ blockMass v b ^ 2 * f b) (cyclicBlockBallIndex c radius j)) /
      Real.sqrt (∑ j, (fun b ↦ blockMass v b ^ 4) (cyclicBlockBallIndex c radius j)) = _
    rw [sum_cyclicBlockBallIndex c hRadius (fun b ↦ blockMass v b ^ 2 * f b),
      sum_cyclicBlockBallIndex c hRadius (fun b ↦ blockMass v b ^ 4)]
  have hf b : |f b| ≤ 3 * ((W : ℝ) + 1) ^ 3 := by
    apply abs_centeredSphericalParticipation_le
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
  have hR : 1 / (L : ℝ) ^ 2 ≤ Real.sqrt (∑ b ∈ S, blockMass v b ^ 4) := by
    calc
      _ = (1 / (L : ℝ)) ^ 2 := by rw [div_pow, one_pow]
      _ ≤ blockMass v c ^ 2 := pow_le_pow_left₀ (by positivity) hc _
      _ = Real.sqrt (blockMass v c ^ 4) := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sqrt_sq (sq_nonneg _)]
      _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun b ↦ blockMass v b ^ 4) (fun b _ ↦ by positivity) hIn)
  rw [hFull, hPart]
  have h := abs_normalizedParticipation_sub_finset_le (blockMass v) f S
    (fun b ↦ (hPos b).le) hv hf (by positivity) hOut (by positivity) hR
  convert h using 2
  field_simp

end NHBandPoisson

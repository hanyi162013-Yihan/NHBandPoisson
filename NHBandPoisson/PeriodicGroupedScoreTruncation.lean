module

public import NHBandPoisson.PeriodicGroupedScoreReadout
public import NHBandPoisson.PeriodicGroupedPowerTruncation

/-! The whole-eigenline weighted readout is close to its collar
readout whenever each block score is bounded on the share simplex. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

variable {I X : Type*} [Fintype I]
variable {W L k : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]
local notation "Index" => Fin (Fintype.card (Site (W + 1) L))

set_option maxHeartbeats 1700000 in
theorem abs_periodicGroupedScore_sub_neighborhood_le
    (R : FullAnchorInput (W + 1) L → X) (e : I → ℕ) (g : I → Fin k)
    (F : (Fin (W + 1) → ℝ) → EuclideanSpace ℝ I)
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (x : FullAnchorInput (W + 1) L) (i : I) (hPower : e i ≠ 0)
    (B : ℝ) (hB₀ : 0 ≤ B)
    (hB : ∀ u : Fin (W + 1) → ℝ, (∀ j, u j ∈ Icc (0 : ℝ) 1) → |F u i| ≤ B)
    {radius : ℕ} (hRadius : 2 * radius + 1 ≤ L)
    {v : BandVector (W + 1) L} (hv : totalMass v = 1) (hPos : ∀ b, 0 < blockMass v b)
    (hP : (fullRankSelectedEigenpair left s z r x (g i)).2 = lineProjector v)
    (hMax : IsBlockMassMaximizer (blockMass v) ((readFullRankAnchorSubfamily left s z r x).2 (g i)))
    {η : ℝ} (hTail : 1 - η ≤ ∑ b ∈ cyclicBlockBall ((readFullRankAnchorSubfamily left s z r x).2 (g i)) radius,
      blockMass v b) :
    |(periodicGroupedFullScoreObservation R e g F left s z r x).2 i -
      (periodicGroupedNeighborhoodScoreObservation R e g F left s z r radius x).2 i| ≤
      B * η * ((L : ℝ) ^ (e i) + (L : ℝ) ^ (2 * e i)) := by
  let c := (readFullRankAnchorSubfamily left s z r x).2 (g i)
  let S := cyclicBlockBall c radius
  let P := (fullRankSelectedEigenpair left s z r x (g i)).2
  let a b := (blockMass v b) ^ (e i)
  let f b := F (eigenlineCoordinateShares P b) i
  have hFull : (periodicGroupedFullScoreObservation R e g F left s z r x).2 i =
      (∑ b, a b * f b) / Real.sqrt (∑ b, a b ^ 2) := by
    have hM b : markedBlockMass P b = blockMass v b := by
      rw [show P = lineProjector v from hP, markedBlockMass_lineProjector]
    change (∑ b, unitBlockPowerWeights (e i) (markedBlockMass P) b * f b) = _
    simp only [unitBlockPowerWeights, hM, div_mul_eq_mul_div, ← Finset.sum_div, a]
  have hPart : (periodicGroupedNeighborhoodScoreObservation R e g F left s z r radius x).2 i =
      (∑ b ∈ S, a b * f b) / Real.sqrt (∑ b ∈ S, a b ^ 2) := by
    have hM (j : Fin (2 * radius + 1)) :
        fullRankNeighborhoodMasses left s z r radius x (g i) j = blockMass v (cyclicBlockBallIndex c radius j) := by
      unfold fullRankNeighborhoodMasses
      rw [hP, markedBlockMass_lineProjector]
      rfl
    have hU (j : Fin (2 * radius + 1)) :
        fullRankNeighborhoodShares left s z r radius x (g i, j) =
          eigenlineCoordinateShares P (cyclicBlockBallIndex c radius j) := rfl
    rw [periodicGroupedNeighborhoodScoreObservation_apply]
    simp only [unitBlockPowerWeights, hM, hU, div_mul_eq_mul_div, ← Finset.sum_div]
    change (∑ j, (fun b ↦ a b * f b) (cyclicBlockBallIndex c radius j)) /
      Real.sqrt (∑ j, (fun b ↦ a b ^ 2) (cyclicBlockBallIndex c radius j)) = _
    rw [sum_cyclicBlockBallIndex c hRadius (fun b ↦ a b * f b),
      sum_cyclicBlockBallIndex c hRadius (fun b ↦ a b ^ 2)]
  have hf b : |f b| ≤ B := by
    apply hB
    intro j
    unfold eigenlineCoordinateShares
    rw [show P = lineProjector v from hP, lineProjector_apply_diag, markedBlockMass_lineProjector]
    exact ⟨div_nonneg (sq_nonneg _) (hPos b).le, (div_le_one (hPos b)).mpr
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v (b, j)‖) (Finset.mem_univ j))⟩
  have hIn : c ∈ S := mem_cyclicBlockBall.mpr (by rw [cyclicBlockDistance_self]; exact Nat.zero_le _)
  obtain ⟨hSum, hOmitted, hR⟩ := massPowerTruncation_bounds (fun b ↦ (hPos b).le) hv hMax S hIn hTail hPower
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  rw [hFull, hPart]
  have h := abs_normalizedWeightedSum_sub_finset_le a f S (fun b ↦ pow_nonneg (hPos b).le _)
    hSum hf hB₀ hOmitted (one_div_pos.mpr (pow_pos hL _)) hR
  convert h using 2
  field_simp
  rw [pow_mul]
  ring

end NHBandPoisson

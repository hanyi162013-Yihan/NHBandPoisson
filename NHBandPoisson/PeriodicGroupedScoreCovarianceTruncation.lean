module

public import NHBandPoisson.PeriodicGroupedScoreReadout
public import NHBandPoisson.PeriodicGroupedPowerTruncation

/-! Truncation of the covariance only depends on the weight rows and
the reference covariance entry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W L k : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]
local notation "Index" => Fin (Fintype.card (Site (W + 1) L))

set_option maxHeartbeats 1500000 in
theorem abs_periodicRankFullScoreCovariance_sub_neighborhood_apply_le
    (K : GaussianCovarianceCone I) (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (x : FullAnchorInput (W + 1) L) (i l : I) (hGroup : g i = g l)
    (hi : p i ≠ 0) (hl : p l ≠ 0) {radius : ℕ} (hRadius : 2 * radius + 1 ≤ L)
    {v : BandVector (W + 1) L} (hv : totalMass v = 1) (hPos : ∀ b, 0 < blockMass v b)
    (hP : (fullRankSelectedEigenpair left s z r x (g i)).2 = lineProjector v)
    (hMax : IsBlockMassMaximizer (blockMass v) ((readFullRankAnchorSubfamily left s z r x).2 (g i)))
    {η : ℝ} (hTail : 1 - η ≤ ∑ b ∈ cyclicBlockBall ((readFullRankAnchorSubfamily left s z r x).2 (g i)) radius,
      blockMass v b) :
    |(periodicRankFullScoreCovariance K p g left s z r x).val i l -
      (periodicRankNeighborhoodScoreCovariance K p g left s z r radius x).val i l| ≤
      |K.val i l| *
        (η * (((L : ℝ) ^ p i + (L : ℝ) ^ (2 * p i)) + ((L : ℝ) ^ p l + (L : ℝ) ^ (2 * p l)))) := by
  let c := (readFullRankAnchorSubfamily left s z r x).2 (g i)
  let S := cyclicBlockBall c radius
  let C := K.val i l
  let a b := blockMass v b ^ p i
  let b j := blockMass v j ^ p l
  have hc : c ∈ S := mem_cyclicBlockBall.mpr (by rw [cyclicBlockDistance_self]; exact Nat.zero_le _)
  obtain ⟨hai, haTail, haLower⟩ := massPowerTruncation_bounds (fun j ↦ (hPos j).le) hv hMax S hc hTail hi
  obtain ⟨hbi, hbTail, hbLower⟩ := massPowerTruncation_bounds (fun j ↦ (hPos j).le) hv hMax S hc hTail hl
  let F := periodicRankFullPowerMasses left s z r x
  let M := fullRankNeighborhoodMasses left s z r radius x
  have hFull : F (g i) = blockMass v := funext fun j ↦ by
    change markedBlockMass (fullRankSelectedEigenpair left s z r x (g i)).2 j = _
    rw [hP, markedBlockMass_lineProjector]
  have hPart : M (g i) = blockMass v ∘ cyclicBlockBallIndex c radius := funext fun j ↦ by
    unfold M fullRankNeighborhoodMasses
    rw [hP, markedBlockMass_lineProjector]
    rfl
  have hGramF : (periodicRankFullScoreCovariance K p g left s z r x).val i l =
      C * ∑ j, (a j / Real.sqrt (∑ t, a t ^ 2)) * (b j / Real.sqrt (∑ t, b t ^ 2)) := by
    unfold periodicRankFullScoreCovariance
    rw [groupedScoreCovariance_apply, ite_eq_left hGroup]
    change C * (∑ j, unitBlockPowerWeights (p i) (F (g i)) j * unitBlockPowerWeights (p l) (F (g l)) j) = _
    rw [← hGroup, hFull]
    rfl
  have hGramS : (periodicRankNeighborhoodScoreCovariance K p g left s z r radius x).val i l =
      C * ∑ j ∈ S, (a j / Real.sqrt (∑ t ∈ S, a t ^ 2)) * (b j / Real.sqrt (∑ t ∈ S, b t ^ 2)) := by
    unfold periodicRankNeighborhoodScoreCovariance
    rw [groupedScoreCovariance_apply, ite_eq_left hGroup]
    change C * (∑ j, unitBlockPowerWeights (p i) (M (g i)) j * unitBlockPowerWeights (p l) (M (g l)) j) = _
    rw [← hGroup, hPart]
    unfold unitBlockPowerWeights
    change C * (∑ j, (a (cyclicBlockBallIndex c radius j) /
        Real.sqrt (∑ t, (fun j ↦ a j ^ 2) (cyclicBlockBallIndex c radius t))) *
      (b (cyclicBlockBallIndex c radius j) / Real.sqrt (∑ t, (fun j ↦ b j ^ 2) (cyclicBlockBallIndex c radius t)))) = _
    rw [sum_cyclicBlockBallIndex c hRadius (fun j ↦ a j ^ 2), sum_cyclicBlockBallIndex c hRadius (fun j ↦ b j ^ 2)]
    congr 1
    exact sum_cyclicBlockBallIndex c hRadius (fun j ↦ (a j / Real.sqrt (∑ t ∈ S, a t ^ 2)) *
      (b j / Real.sqrt (∑ t ∈ S, b t ^ 2)))
  rw [hGramF, hGramS, ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h := abs_normalizedWeightGram_sub_finset_le a b S
    (fun j ↦ pow_nonneg (hPos j).le _) (fun j ↦ pow_nonneg (hPos j).le _)
    hai hbi haTail hbTail (one_div_pos.mpr (pow_pos hL _)) (one_div_pos.mpr (pow_pos hL _)) haLower hbLower
  convert h using 2
  field_simp
  ring

end NHBandPoisson

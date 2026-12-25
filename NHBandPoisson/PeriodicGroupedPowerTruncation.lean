module

public import NHBandPoisson.PeriodicGroupedPowerReadout
public import NHBandPoisson.TruncatedPowerWeightGram

/-! The same omitted-mass event controls all powers in a rank, including
the off-diagonal covariance between different powers of that eigenline. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem massPowerTruncation_bounds {L j : ℕ} {m : Fin L → ℝ}
    (hm : ∀ b, 0 ≤ m b) (hSum : ∑ b, m b = 1) {c : Fin L}
    (hMax : IsBlockMassMaximizer m c) (S : Finset (Fin L)) (hc : c ∈ S)
    {η : ℝ} (hTail : 1 - η ≤ ∑ b ∈ S, m b) (hj : j ≠ 0) :
    (∑ b, m b ^ j) ≤ 1 ∧ (∑ b ∈ Finset.univ \ S, m b ^ j) ≤ η ∧
      1 / (L : ℝ) ^ j ≤ Real.sqrt (∑ b ∈ S, (m b ^ j) ^ 2) := by
  have hOut : (∑ b ∈ Finset.univ \ S, m b) ≤ η := by
    have hS := (Finset.sum_sdiff (f := m) (Finset.subset_univ S)).trans hSum
    linarith
  have hPow b : m b ^ j ≤ m b :=
    pow_le_of_le_one (hm b) ((Finset.single_le_sum (fun b _ ↦ hm b) (Finset.mem_univ b)).trans_eq hSum) hj
  refine ⟨(Finset.sum_le_sum fun b _ ↦ hPow b).trans_eq hSum,
    (Finset.sum_le_sum fun b _ ↦ hPow b).trans hOut, ?_⟩
  have hL : (0 : ℝ) < L := by exact_mod_cast c.isLt.pos
  have hC : 1 / (L : ℝ) ≤ m c := by
    rw [div_le_iff₀ hL]
    calc
      1 = ∑ b, m b := hSum.symm
      _ ≤ ∑ _ : Fin L, m c := Finset.sum_le_sum fun b _ ↦ hMax b
      _ = _ := by simp [mul_comm]
  calc
    _ = (1 / (L : ℝ)) ^ j := by rw [div_pow, one_pow]
    _ ≤ m c ^ j := pow_le_pow_left₀ (by positivity) hC _
    _ = Real.sqrt ((m c ^ j) ^ 2) := (Real.sqrt_sq (pow_nonneg (hm c) _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ ↦ sq_nonneg (m b ^ j)) hc)

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable {W L k : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]
local notation "Index" => Fin (Fintype.card (Site (W + 1) L))

theorem abs_periodicGroupedPower_sub_neighborhood_le (R : FullAnchorInput (W + 1) L → X)
    (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (x : FullAnchorInput (W + 1) L) (i : I) (hPower : p i ≠ 0) {radius : ℕ} (hRadius : 2 * radius + 1 ≤ L)
    {v : BandVector (W + 1) L} (hv : totalMass v = 1) (hPos : ∀ b, 0 < blockMass v b)
    (hP : (fullRankSelectedEigenpair left s z r x (g i)).2 = lineProjector v)
    (hMax : IsBlockMassMaximizer (blockMass v) ((readFullRankAnchorSubfamily left s z r x).2 (g i)))
    {η : ℝ} (hTail : 1 - η ≤ ∑ b ∈ cyclicBlockBall ((readFullRankAnchorSubfamily left s z r x).2 (g i)) radius,
      blockMass v b) :
    |(periodicGroupedFullPowerObservation R p g left s z r x).2 i -
      (periodicGroupedNeighborhoodPowerObservation R p g left s z r radius x).2 i| ≤
      2 * (((W + 1 : ℕ) : ℝ)) ^ (p i + 1) * η * ((L : ℝ) ^ (p i) + (L : ℝ) ^ (2 * p i)) := by
  have h := abs_periodicRankPower_sub_neighborhood_le (fun _ : Fin k ↦ p i) left s z r x (g i)
    hPower hRadius hv hPos hP hMax hTail
  rw [periodicGroupedNeighborhoodPowerObservation_apply]
  rw [periodicRankNeighborhoodPowerObservation_apply] at h
  exact h

set_option maxHeartbeats 1500000 in
theorem abs_periodicRankFullPowerCovariance_sub_neighborhood_apply_le
    (p : I → ℕ) (g : I → Fin k) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (x : FullAnchorInput (W + 1) L) (i l : I) (hGroup : g i = g l)
    (hi : p i ≠ 0) (hl : p l ≠ 0) {radius : ℕ} (hRadius : 2 * radius + 1 ≤ L)
    {v : BandVector (W + 1) L} (hv : totalMass v = 1) (hPos : ∀ b, 0 < blockMass v b)
    (hP : (fullRankSelectedEigenpair left s z r x (g i)).2 = lineProjector v)
    (hMax : IsBlockMassMaximizer (blockMass v) ((readFullRankAnchorSubfamily left s z r x).2 (g i)))
    {η : ℝ} (hTail : 1 - η ≤ ∑ b ∈ cyclicBlockBall ((readFullRankAnchorSubfamily left s z r x).2 (g i)) radius,
      blockMass v b) :
    |(periodicRankFullPowerCovariance p g left s z r x).val i l -
      (periodicRankNeighborhoodPowerCovariance p g left s z r radius x).val i l| ≤
      |sphericalPowerMomentCovariance p i l| *
        (η * (((L : ℝ) ^ p i + (L : ℝ) ^ (2 * p i)) + ((L : ℝ) ^ p l + (L : ℝ) ^ (2 * p l)))) := by
  let c := (readFullRankAnchorSubfamily left s z r x).2 (g i)
  let S := cyclicBlockBall c radius
  let C := sphericalPowerMomentCovariance p i l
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
  have hGramF : (periodicRankFullPowerCovariance p g left s z r x).val i l =
      C * ∑ j, (a j / Real.sqrt (∑ t, a t ^ 2)) * (b j / Real.sqrt (∑ t, b t ^ 2)) := by
    unfold periodicRankFullPowerCovariance
    rw [groupedPowerMomentCovariance_apply, ite_eq_left hGroup]
    change C * (∑ j, unitBlockPowerWeights (p i) (F (g i)) j * unitBlockPowerWeights (p l) (F (g l)) j) = _
    rw [← hGroup, hFull]
    rfl
  have hGramS : (periodicRankNeighborhoodPowerCovariance p g left s z r radius x).val i l =
      C * ∑ j ∈ S, (a j / Real.sqrt (∑ t ∈ S, a t ^ 2)) * (b j / Real.sqrt (∑ t ∈ S, b t ^ 2)) := by
    unfold periodicRankNeighborhoodPowerCovariance
    rw [groupedPowerMomentCovariance_apply, ite_eq_left hGroup]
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

theorem exists_covarianceDist_le_mul_entryBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A B : GaussianCovarianceCone I) {a : ℝ}, 0 ≤ a →
      (∀ i j, |A.val i j - B.val i j| ≤ a) → dist A B ≤ C * a := by
  let T := (Matrix.ofLinearEquiv ℝ : (I → I → ℝ) ≃ₗ[ℝ] Matrix I I ℝ).toLinearMap.toContinuousLinearMap
  refine ⟨‖T‖, ContinuousLinearMap.opNorm_nonneg T, fun A B a ha h ↦ ?_⟩
  let f (S : GaussianCovarianceCone I) : I → I → ℝ := fun i j ↦ S.val i j
  have hNear : dist (f A) (f B) ≤ a := (dist_pi_le_iff ha).mpr fun i ↦
    (dist_pi_le_iff ha).mpr fun j ↦ by rw [Real.dist_eq]; exact h i j
  have hL := T.lipschitzWith.dist_le_mul (f A) (f B)
  change dist A B ≤ ‖T‖ * dist (f A) (f B) at hL
  exact hL.trans (mul_le_mul_of_nonneg_left hNear (ContinuousLinearMap.opNorm_nonneg T))

end NHBandPoisson

module

public import NHBandPoisson.CrossoverSpatialAngularSuppression
public import NHBandPoisson.GinibreRingAugmentedRadialChart
public import NHBandPoisson.CrossoverUnitaryBlockLinearization
public import NHBandPoisson.CrossoverWishartRadialDefectRows

/-! Each angular defect uses a fixed amount of the angular energy. The
radial and angular row penalties can therefore be bounded separately. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

noncomputable def crossoverAngularRadiusDefectSites (r : ℝ) (Y : J → ComplexUnitary F) : Finset J := by
  classical
  exact Finset.univ.filter fun i => ∃ j, cyclicBlockDistance i j ≤ 1 ∧ r < ‖(Y i).val - (Y j).val‖

theorem mem_crossoverAngularRadiusDefectSites (r : ℝ) (Y : J → ComplexUnitary F) (i : J) :
    i ∈ crossoverAngularRadiusDefectSites r Y ↔ ∃ j, cyclicBlockDistance i j ≤ 1 ∧ r < ‖(Y i).val - (Y j).val‖ := by
  simp [crossoverAngularRadiusDefectSites]

private theorem sq_norm_unitary_difference_le_hilbertSchmidtSq (A B : ComplexUnitary F) :
    ‖A.val - B.val‖ ^ 2 ≤ ginibreHilbertSchmidtSq ((B⁻¹ * A).val - 1) := by
  have h : (B⁻¹ * A).val - (1 : M) = (B⁻¹).val * (A.val - B.val) := by
    rw [Matrix.mul_sub, show (B⁻¹).val * B.val = 1 from Unitary.star_mul_self_of_mem B.property]
    rfl
  have hNorm : ‖(B⁻¹ * A).val - (1 : M)‖ = ‖A.val - B.val‖ := by
    rw [h, CStarRing.norm_coe_unitary_mul]
  have hSq := l2_norm_le_sqrt_ginibreHilbertSchmidtSq ((B⁻¹ * A).val - 1)
  have hNonneg : 0 ≤ ginibreHilbertSchmidtSq ((B⁻¹ * A).val - 1) := by
    open scoped ComplexOrder in
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  have hPow := pow_le_pow_left₀ (norm_nonneg _) hSq 2
  rwa [hNorm, Real.sq_sqrt hNonneg] at hPow

theorem sq_mul_card_crossoverAngularRadiusDefectSites_le (Y : J → ComplexUnitary F) {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 * ((crossoverAngularRadiusDefectSites r Y).card : ℝ) ≤ ∑ i, ginibreRingAngularGap Y i := by
  classical
  let D := crossoverAngularRadiusDefectSites r Y
  have hPoint (i : J) (hi : i ∈ D) : r ^ 2 ≤ ginibreRingAngularGap Y i := by
    obtain ⟨j, hj, hDist⟩ := (mem_crossoverAngularRadiusDefectSites r Y i).mp hi
    rcases ginibre_cyclicBlockDistance_le_one_cases i j hj with hEq | hNext | hPrev
    · subst j
      simp only [sub_self, norm_zero] at hDist
      exact (not_lt_of_ge hr hDist).elim
    · subst j
      have hSq := (pow_le_pow_left₀ hr hDist.le 2).trans
        (sq_norm_unitary_difference_le_hilbertSchmidtSq (Y i) (Y (finRotate (l + 1) i)))
      unfold ginibreRingAngularGap
      refine hSq.trans (le_add_of_nonneg_left ?_)
      exact ginibreAngularStepEnergy_nonneg _
    · subst j
      have hSq := (pow_le_pow_left₀ hr hDist.le 2).trans
        (sq_norm_unitary_difference_le_hilbertSchmidtSq (Y i) (Y ((finRotate (l + 1)).symm i)))
      unfold ginibreRingAngularGap
      refine hSq.trans (le_add_of_nonneg_right ?_)
      exact ginibreAngularStepEnergy_nonneg _
  calc
    _ = ∑ _i ∈ D, r ^ 2 := by simp [nsmul_eq_mul, mul_comm, D]
    _ ≤ ∑ i ∈ D, ginibreRingAngularGap Y i := Finset.sum_le_sum hPoint
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun i _ _ =>
      (ginibreRingAngularGap_range Y i).1

theorem crossoverAngularRadiusDefectSites_cost_mul_exp_le (Y : J → ComplexUnitary F)
    {r K σ t : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hσ : 0 ≤ σ) (hCost : K ≤ Real.exp (σ * r ^ 2)) :
    K ^ (crossoverAngularRadiusDefectSites r Y).card * Real.exp (-t * ∑ i, ginibreRingAngularGap Y i) ≤
      Real.exp (-(t - σ) * ∑ i, ginibreRingAngularGap Y i) := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK hCost _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (sq_mul_card_crossoverAngularRadiusDefectSites_le Y hr) hσ
  nlinarith only [h]

end NHBandPoisson

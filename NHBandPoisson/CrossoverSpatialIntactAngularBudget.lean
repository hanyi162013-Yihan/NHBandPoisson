module

public import NHBandPoisson.CrossoverSpatialOrdinaryIntactWeight
public import NHBandPoisson.CrossoverAngularPairQuarticBound

/-! Damaged sites can pay their polynomial costs while every intact
pair keeps the true angular precision. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "M" => Matrix F F ℂ

theorem sq_le_ginibreRingAngularGap_of_mem_defect_site
    (Y : J → ComplexUnitary F) {q : ℝ} (hq : 0 ≤ q) {i : J}
    (hi : i ∈ crossoverAngularRadiusDefectSites q Y) : q^2 ≤ ginibreRingAngularGap Y i := by
  have hEnergy (V U : ComplexUnitary F) :
      ‖U.val - V.val‖^2 ≤ ginibreAngularStepEnergy (V⁻¹ * U) := by
    have h : (V⁻¹ * U).val - (1 : M) = (V⁻¹).val * (U.val - V.val) := by
      rw [Matrix.mul_sub, show (V⁻¹).val * V.val = 1 from Unitary.star_mul_self_of_mem V.property]
      rfl
    have hNorm := l2_norm_le_sqrt_ginibreHilbertSchmidtSq ((V⁻¹ * U).val - 1)
    have hNormEq : ‖(V⁻¹ * U).val - (1 : M)‖ = ‖U.val - V.val‖ := by
      rw [h, CStarRing.norm_coe_unitary_mul]
    rw [hNormEq] at hNorm
    have hn : 0 ≤ ginibreAngularStepEnergy (V⁻¹ * U) := ginibreAngularStepEnergy_nonneg _
    have hPow := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    change ‖U.val - V.val‖^2 ≤ (Real.sqrt (ginibreAngularStepEnergy (V⁻¹ * U)))^2 at hPow
    simpa only [Real.sq_sqrt hn] using hPow
  obtain ⟨j, hj, hNear⟩ := (mem_crossoverAngularRadiusDefectSites q Y i).mp hi
  rcases ginibre_cyclicBlockDistance_le_one_cases i j hj with h | h | h
  · subst j
    rw [sub_self, norm_zero] at hNear
    exact (not_lt_of_ge hq hNear).elim
  · subst j
    unfold ginibreRingAngularGap
    exact ((pow_le_pow_left₀ hq hNear.le 2).trans (hEnergy _ _)).trans
      (le_add_of_nonneg_left (ginibreAngularStepEnergy_nonneg _))
  · subst j
    unfold ginibreRingAngularGap
    exact ((pow_le_pow_left₀ hq hNear.le 2).trans (hEnergy _ _)).trans
      (le_add_of_nonneg_right (ginibreAngularStepEnergy_nonneg _))

theorem sq_mul_card_crossoverAngularRadiusDefectSites_le_sum_on
    (Y : J → ComplexUnitary F) {q : ℝ} (hq : 0 ≤ q) (D : Finset J)
    (hD : crossoverAngularRadiusDefectSites q Y ⊆ D) :
    q^2 * ((crossoverAngularRadiusDefectSites q Y).card : ℝ) ≤ ∑ i ∈ D, ginibreRingAngularGap Y i := by
  calc
    _ = ∑ _i ∈ crossoverAngularRadiusDefectSites q Y, q^2 := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ crossoverAngularRadiusDefectSites q Y, ginibreRingAngularGap Y i :=
      Finset.sum_le_sum fun _ hi => sq_le_ginibreRingAngularGap_of_mem_defect_site Y hq hi
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hD fun i _ _ => (ginibreRingAngularGap_range Y i).1

theorem crossoverOrdinaryIntactAngularWeight_eq
    (D : Finset J) (n : ℕ) (c : ℝ) (Y : J → ComplexUnitary F) :
    crossoverOrdinaryIntactAngularWeight D n c Y =
      (∏ i ∈ Finset.univ \ D, ‖(ginibreRingRadialAngularFactor Y i).det‖ ^ n) *
        Real.exp (-c * (n : ℝ) * ∑ i ∈ D, ginibreRingAngularGap Y i) := by
  classical
  unfold crossoverOrdinaryIntactAngularWeight
  rw [← Finset.prod_sdiff (Finset.subset_univ D)]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2
  · rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i hi => ite_eq_left hi

theorem crossoverOrdinaryIntactAngularWeight_mul_defect_le
    (D : Finset J) (n : ℕ) (Y : J → ComplexUnitary F)
    {q c K σ : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (hD : crossoverAngularRadiusDefectSites q Y ⊆ D)
    (hCost : K ≤ Real.exp (σ * (n : ℝ) * q^2)) :
    crossoverOrdinaryIntactAngularWeight D n c Y * K^(crossoverAngularRadiusDefectSites q Y).card ≤
      crossoverOrdinaryIntactAngularWeight D n (c - σ) Y := by
  rw [crossoverOrdinaryIntactAngularWeight_eq, crossoverOrdinaryIntactAngularWeight_eq]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK hCost _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (sq_mul_card_crossoverAngularRadiusDefectSites_le_sum_on Y hq D hD)
    (mul_nonneg hσ (Nat.cast_nonneg n))
  linarith only [show (σ * (n : ℝ)) * (q^2 * ((crossoverAngularRadiusDefectSites q Y).card : ℝ)) ≤
    (σ * (n : ℝ)) * (∑ i ∈ D, ginibreRingAngularGap Y i) from h]

set_option maxHeartbeats 2400000 in
theorem exists_crossoverOrdinaryIntactAngularWeight_le_pair_quartic (k : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {l : ℕ}, 3 ≤ l + 1 →
      ∀ (D : Finset (Fin (l + 1))) (n : ℕ) (c : ℝ) (Y : Fin (l + 1) → ComplexUnitary (Fin (k + 1)))
        (Ξ : Fin (l + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ),
      ∀ hΞ : ∀ i : Fin (l + 1), (Ξ i).IsHermitian,
      (∀ (i : Fin (l + 1)), i ∉ D → let j := (finRotate (l + 1)).symm i;
        ginibreRingAngularIncrement Y j = ginibreHermitianExponential (Ξ j) (hΞ j) ∧
        ginibreRingAngularIncrement Y i = ginibreHermitianExponential (Ξ i) (hΞ i) ∧
        ginibreMatrixOperatorNorm (Ξ j) ≤ δ ∧ ginibreMatrixOperatorNorm (Ξ i) ≤ δ) →
      crossoverOrdinaryIntactAngularWeight D n c Y ≤
        Real.exp (-(n : ℝ) * (∑ i ∈ Finset.univ \ D,
            crossoverAngularPairQuadratic (Ξ ((finRotate (l + 1)).symm i)) (Ξ i)) +
          C * (n : ℝ) * (∑ i ∈ Finset.univ \ D, ((ginibreMatrixOperatorNorm (Ξ ((finRotate (l + 1)).symm i)))^4 +
            (ginibreMatrixOperatorNorm (Ξ i))^4)) -
          c * (n : ℝ) * (∑ i ∈ D, ginibreRingAngularGap Y i)) := by
  obtain ⟨δ, C, hδ, hC, H⟩ := exists_norm_ginibreOrdinaryAngularSite_det_pow_le_pair_quartic (Nat.succ_pos k)
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro l hL D n c Y Ξ hΞ hReg
  classical
  let ψ := crossoverAngularPairQuadratic (k := k + 1)
  let X (i : Fin (l + 1)) := Ξ ((finRotate (l + 1)).symm i)
  let v (i : Fin (l + 1)) := ginibreMatrixOperatorNorm (X i)^4 + ginibreMatrixOperatorNorm (Ξ i)^4
  have hSite (i : Fin (l + 1)) (hi : i ∈ Finset.univ \ D) :
      ‖(ginibreRingRadialAngularFactor Y i).det‖ ^ n ≤
        Real.exp (-(n : ℝ) * ψ (X i) (Ξ i) + C * (n : ℝ) * v i) := by
    obtain ⟨hPrev, hHere, hp, hh⟩ := hReg i (Finset.mem_sdiff.mp hi).2
    rw [ginibreRingRadialAngularFactor_eq_exponential_of_pair hL Y i (X i) (Ξ i) (hΞ _) (hΞ i) hPrev hHere]
    exact H _ _ (hΞ _) (hΞ i) hp hh n
  rw [crossoverOrdinaryIntactAngularWeight_eq]
  refine (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => by positivity) hSite) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  simp only [ψ, X, v]
  ring

end NHBandPoisson

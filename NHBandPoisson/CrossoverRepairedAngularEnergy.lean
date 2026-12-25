module

public import NHBandPoisson.CrossoverUnitaryCycleRepair
public import NHBandPoisson.CrossoverUnitaryBlockLinearization
public import NHBandPoisson.GinibreClippedLogNorm

/-! The regular angular path can be described in Hermitian coordinates
with quadratic energy controlled by the original angular action. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l + 1)
local notation "U" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem ginibreHilbertSchmidtSq_le_card_sq_mul_l2_norm_sq (A : M) :
    ginibreHilbertSchmidtSq A ≤ (k : ℝ)^2 * ‖A‖^2 := by
  rw [ginibreHilbertSchmidtSq_eq_sum]
  calc
    _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ‖A‖^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_ginibreL2OperatorNorm A i j) 2
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

set_option maxHeartbeats 2300000 in
theorem ginibreRingRelativeUnitary_repaired_step_le (Y Z : J → U) (q η : ℝ)
    (hZ : ∀ i j, cyclicBlockDistance i j ≤ 1 →
      ‖ginibreRingRelativeUnitary Z i j - (1 : M)‖ ≤ q + η)
    (hClose : ∀ i j, cyclicBlockDistance i j ≤ 1 →
      ‖ginibreRingRelativeUnitary Y i j - (1 : M)‖ ≤ q →
      ‖ginibreRingRelativeUnitary Z i j - ginibreRingRelativeUnitary Y i j‖ ≤ η)
    (i : J) :
    ‖(ginibreRingAngularIncrement Z i).val - (1 : M)‖ ≤
      ‖(ginibreRingAngularIncrement Y i).val - (1 : M)‖ + η := by
  let j := finRotate (l + 1) i
  have hij : cyclicBlockDistance i j ≤ 1 := cyclicBlockDistance_finRotate_le i
  change ‖((Z i)⁻¹ * Z j).val - (1 : M)‖ ≤ ‖((Y i)⁻¹ * Y j).val - (1 : M)‖ + η
  rw [← l2_norm_ginibreRingRelativeUnitary_sub_one Z i j, ← l2_norm_ginibreRingRelativeUnitary_sub_one Y i j]
  let a : M := ginibreRingRelativeUnitary Z i j
  let b : M := ginibreRingRelativeUnitary Y i j
  change ‖a - 1‖ ≤ ‖b - 1‖ + η
  by_cases hGood : ‖b - 1‖ ≤ q
  · have hNear : ‖a - b‖ ≤ η := hClose i j hij hGood
    rw [← sub_add_sub_cancel a b (1 : M)]
    calc
      _ ≤ ‖a - b‖ + ‖b - 1‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hNear]
  · have hBad : q ≤ ‖b - 1‖ := le_of_not_ge hGood
    have hBound : ‖a - 1‖ ≤ q + η := hZ i j hij
    linarith only [hBad, hBound]

set_option maxHeartbeats 5200000 in
theorem exists_ginibreRingRepairedAngularCoordinates (k : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ s K : ℝ, 0 < s ∧ 0 < K ∧ ∀ {l : ℕ} (Y Z : Fin (l + 1) → ComplexUnitary (Fin k))
      (q η : ℝ), 0 ≤ η → q + η ≤ s →
      (∀ i j, cyclicBlockDistance i j ≤ 1 → ‖ginibreRingRelativeUnitary Z i j - 1‖ ≤ q + η) →
      (∀ i j, cyclicBlockDistance i j ≤ 1 → ‖ginibreRingRelativeUnitary Y i j - 1‖ ≤ q →
        ‖ginibreRingRelativeUnitary Z i j - ginibreRingRelativeUnitary Y i j‖ ≤ η) →
      ∃ Ξ : Fin (l + 1) → Matrix (Fin k) (Fin k) ℂ, ∃ hΞ : ∀ i, (Ξ i).IsHermitian,
        (∀ i, Z (finRotate (l + 1) i) = Z i * ginibreHermitianExponential (Ξ i) (hΞ i)) ∧
        (∀ i, ginibreMatrixOperatorNorm (Ξ i) ≤ d) ∧
        (∑ i, ginibreMatrixOperatorNorm (Ξ i)^2) ≤
          K * ((∑ i, ginibreRingAngularGap Y i) + (l + 1 : ℝ) * η^2) := by
  obtain ⟨ε, C, ζ, hε, _, hC, _, _, hHerm, hExp, _, hLog, hSmall⟩ :=
    exists_ginibreClippedUnitaryLog_energy (k := k) (show (0 : ℝ) < 1 by norm_num) hd
  let s := Real.sqrt ε / (2 * ((k : ℝ) + 1))
  let K := 2 * C^2 * ((k : ℝ) + 1)^2
  have hs : 0 < s := div_pos (Real.sqrt_pos.2 hε) (by positivity)
  have hKpos : 0 < K := by unfold K; positivity
  refine ⟨s, K, hs, hKpos, ?_⟩
  intro l Y Z q η hη hCut hZ hClose
  let X : Fin (l + 1) → ComplexUnitary (Fin k) := fun j => ginibreRingAngularIncrement Z j
  let T : Fin (l + 1) → ComplexUnitary (Fin k) := fun j => ginibreRingAngularIncrement Y j
  let Ξ : Fin (l + 1) → Matrix (Fin k) (Fin k) ℂ := fun j => ζ (X j)
  have hX (i : Fin (l + 1)) : ‖(X i).val - (1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ s := by
    change ‖((Z i)⁻¹ * Z (finRotate (l+1) i)).val - (1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ s
    rw [← l2_norm_ginibreRingRelativeUnitary_sub_one Z i (finRotate (l + 1) i)]
    exact (hZ i (finRotate (l + 1) i) (cyclicBlockDistance_finRotate_le i)).trans hCut
  have hE (i : Fin (l + 1)) : ginibreAngularStepEnergy (X i) < ε := by
    have hSq := ginibreHilbertSchmidtSq_le_card_sq_mul_l2_norm_sq ((X i).val - (1 : Matrix (Fin k) (Fin k) ℂ))
    have hRad := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hX i) 2)
      (sq_nonneg (k : ℝ))
    refine hSq.trans_lt (hRad.trans_lt ?_)
    have hK : (k : ℝ) * s ≤ ((k : ℝ) + 1) * s := by gcongr; linarith
    have hS : ((k : ℝ) + 1) * s = Real.sqrt ε / 2 := by
      unfold s
      field_simp
    have hPow := pow_le_pow_left₀ (show 0 ≤ (k : ℝ) * s by positivity) hK 2
    rw [hS] at hPow
    calc
      (k : ℝ)^2 * s^2 = ((k : ℝ) * s)^2 := (mul_pow _ _ _).symm
      _ ≤ (Real.sqrt ε / 2)^2 := hPow
      _ = ε / 2^2 := by rw [div_pow, Real.sq_sqrt hε.le]
      _ < ε := by linarith only [hε]
  refine ⟨Ξ, fun i => hHerm (X i), ?_, fun i => hSmall (X i), ?_⟩
  · intro i
    have h : ginibreHermitianExponential (Ξ i) (hHerm (X i)) = X i :=
      Subtype.ext (hExp _ (hE i)).2
    rw [h, show X i = (Z i)⁻¹ * Z (finRotate (l + 1) i) from rfl, mul_inv_cancel_left]
  · have hPoint (i : Fin (l + 1)) : ginibreMatrixOperatorNorm (Ξ i)^2 ≤
        K * (ginibreAngularStepEnergy (T i) + η^2) := by
      have hNonneg : 0 ≤ ginibreMatrixOperatorNorm (Ξ i) := by
        rw [ginibreMatrixOperatorNorm_eq]
        positivity
      have h₁ := pow_le_pow_left₀ hNonneg (hLog (X i)) 2
      change ginibreMatrixOperatorNorm (Ξ i)^2 ≤ _ at h₁
      rw [mul_pow, Real.sq_sqrt (ginibreAngularStepEnergy_nonneg _)] at h₁
      have h₂ := ginibreHilbertSchmidtSq_le_card_sq_mul_l2_norm_sq ((X i).val - (1 : Matrix (Fin k) (Fin k) ℂ))
      have h₃ := pow_le_pow_left₀ (norm_nonneg _) (ginibreRingRelativeUnitary_repaired_step_le Y Z q η hZ hClose i) 2
      change ‖(X i).val - (1 : Matrix (Fin k) (Fin k) ℂ)‖^2 ≤ (‖(T i).val - (1 : Matrix (Fin k) (Fin k) ℂ)‖ + η)^2 at h₃
      have h₄ := pow_le_pow_left₀ (norm_nonneg _)
        (l2_norm_le_sqrt_ginibreHilbertSchmidtSq ((T i).val - (1 : Matrix (Fin k) (Fin k) ℂ))) 2
      change _ ≤ (Real.sqrt (ginibreAngularStepEnergy (T i)))^2 at h₄
      rw [Real.sq_sqrt (ginibreAngularStepEnergy_nonneg _)] at h₄
      have h₅ : (‖(T i).val - (1 : Matrix (Fin k) (Fin k) ℂ)‖ + η)^2 ≤ 2 * (ginibreAngularStepEnergy (T i) + η^2) := by
        nlinarith only [h₄, sq_nonneg (‖(T i).val - (1 : Matrix (Fin k) (Fin k) ℂ)‖ - η)]
      have h₆ := h₂.trans (mul_le_mul_of_nonneg_left (h₃.trans h₅) (sq_nonneg (k : ℝ)))
      refine (h₁.trans (mul_le_mul_of_nonneg_left h₆ (sq_nonneg C))).trans ?_
      unfold K
      have hCk : (k : ℝ)^2 ≤ ((k : ℝ) + 1)^2 := by gcongr; linarith
      calc
        _ = (2 * C^2 * (k : ℝ)^2) * (ginibreAngularStepEnergy (T i) + η^2) := by ring
        _ ≤ _ := by
          gcongr
          exact add_nonneg (ginibreAngularStepEnergy_nonneg _) (sq_nonneg _)
    calc
      _ ≤ ∑ i, K * (ginibreAngularStepEnergy (T i) + η^2) := Finset.sum_le_sum fun i _ => hPoint i
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_ginibreRingAngularGap]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change (∑ i, ginibreAngularStepEnergy (T i)) + (l + 1 : ℝ) * η^2 ≤
          2 * (∑ i, ginibreAngularStepEnergy (T i)) + (l + 1 : ℝ) * η^2
        have hSum : 0 ≤ ∑ i, ginibreAngularStepEnergy (T i) :=
          Finset.sum_nonneg fun i _ => ginibreAngularStepEnergy_nonneg (T i)
        exact add_le_add (le_mul_of_one_le_left hSum (by norm_num : (1 : ℝ) ≤ 2)) le_rfl

end NHBandPoisson

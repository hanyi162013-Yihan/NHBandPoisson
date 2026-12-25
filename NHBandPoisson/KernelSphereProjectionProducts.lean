module

public import NHBandPoisson.KernelSphereCoordinateProducts
public import NHBandPoisson.KernelPhaseMeasure

/-! The mixed moment of a coordinate square and an arbitrary squared
projection follows from sign invariance and the spherical coordinate moments. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped ComplexConjugate ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1300000 in
theorem integral_kernelSphere_coordinate_sq_mul_projection_sq (n : ℕ) (i : Fin (n + 1))
    (a : Fin (n + 1) → ℂ) :
    (∫ z, ‖z i‖ ^ 2 * ‖∑ j, conj (z j) * a j‖ ^ 2 ∂kernelSphereLaw (Fin (n + 1))) =
      (directionLengthSq a + ‖a i‖ ^ 2) / ((n + 1 : ℝ) * (n + 2)) := by
  let I := Fin (n + 1)
  let μ := kernelSphereLaw I
  let w (z : I → ℂ) := ‖z i‖ ^ 2
  let F (z : I → ℂ) := w z * ‖∑ j, conj (z j) * a j‖ ^ 2
  let G (z : I → ℂ) := w z * ∑ j, ‖z j‖ ^ 2 * ‖a j‖ ^ 2
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hF : Measurable F := by dsimp [F, w]; fun_prop
  have hF_nn : 0 ≤ᵐ[μ] F := ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG_nn : 0 ≤ᵐ[μ] G := ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hB : ∀ᵐ z ∂μ, ∀ j, ‖z j‖ ≤ 1 := ae_norm_kernelSphere_coordinate_le_one
  have hIF : Integrable F μ := by
    apply Integrable.of_bound hF.aestronglyMeasurable ((∑ j, ‖a j‖) ^ 2)
    filter_upwards [hB, hF_nn] with z hz hp
    rw [Real.norm_of_nonneg hp]
    have hNorm : ‖∑ j, conj (z j) * a j‖ ≤ ∑ j, ‖a j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul_of_nonneg_right (hz j) (norm_nonneg _)).trans_eq (one_mul _))
    have hw' : w z ≤ 1 := by dsimp [w]; nlinarith [hz i, norm_nonneg (z i)]
    change w z * ‖∑ j, conj (z j) * a j‖ ^ 2 ≤ _
    calc
      _ ≤ 1 * ‖∑ j, conj (z j) * a j‖ ^ 2 := mul_le_mul_of_nonneg_right hw' (sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; gcongr
  have hTerm j : Integrable (fun z : I → ℂ ↦ (w z * ‖z j‖ ^ 2) * ‖a j‖ ^ 2) μ := by
    apply Integrable.of_bound (by dsimp [w]; fun_prop) (‖a j‖ ^ 2)
    filter_upwards [hB] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))]
    have hi : w z ≤ 1 := by dsimp [w]; nlinarith [hz i, norm_nonneg (z i)]
    have hj : ‖z j‖ ^ 2 ≤ 1 := by nlinarith [hz j, norm_nonneg (z j)]
    have hW : w z * ‖z j‖ ^ 2 ≤ 1 := by
      simpa only [one_mul] using mul_le_mul hi hj (sq_nonneg ‖z j‖) (zero_le_one : (0 : ℝ) ≤ 1)
    exact (mul_le_mul_of_nonneg_right hW (sq_nonneg _)).trans_eq (one_mul _)
  have hGS (z : I → ℂ) : G z = ∑ j, (w z * ‖z j‖ ^ 2) * ‖a j‖ ^ 2 := by
    unfold G
    simp only [Finset.mul_sum, mul_assoc]
  have hGE : G = (fun z ↦ ∑ j, (w z * ‖z j‖ ^ 2) * ‖a j‖ ^ 2) := funext hGS
  have hIG : Integrable G μ := by
    rw [hGE]
    exact integrable_finsetSum _ (fun j _ ↦ hTerm j)
  have hAvg := lintegral_omittedDirection_norm_sq μ kernelSphereLaw_measurePreserving_signChange
    (fun z ↦ ENNReal.ofReal (w z)) (ENNReal.measurable_ofReal.comp hw)
    (fun s z ↦ by
      change ENNReal.ofReal (‖signChangeDirection s z i‖ ^ 2) = ENNReal.ofReal (‖z i‖ ^ 2)
      rw [norm_signChangeDirection]) a
  have hF' (z : I → ℂ) : ENNReal.ofReal (F z) = ENNReal.ofReal (w z) * ENNReal.ofReal (‖∑ j, conj (z j) * a j‖ ^ 2) :=
    ENNReal.ofReal_mul (sq_nonneg _)
  have hG' (z : I → ℂ) : ENNReal.ofReal (G z) = ENNReal.ofReal (w z) * ENNReal.ofReal (∑ j, ‖z j‖ ^ 2 * ‖a j‖ ^ 2) :=
    ENNReal.ofReal_mul (sq_nonneg _)
  simp_rw [← hF', ← hG', ← ofReal_integral_eq_lintegral_ofReal hIF hF_nn,
    ← ofReal_integral_eq_lintegral_ofReal hIG hG_nn] at hAvg
  have hEq : (∫ z, F z ∂μ) = ∫ z, G z ∂μ := by
    have h := congrArg ENNReal.toReal hAvg
    simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hF_nn), ENNReal.toReal_ofReal (integral_nonneg_of_ae hG_nn)] using h
  change (∫ z, F z ∂μ) = _
  rw [hEq, hGE, integral_finsetSum _ (fun j _ ↦ hTerm j)]
  simp_rw [integral_mul_const]
  change (∑ j, (∫ z, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 ∂kernelSphereLaw (Fin (n + 1))) * ‖a j‖ ^ 2) = _
  simp_rw [integral_kernelSphere_coordinate_sq_mul_sq, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have hCoeff (j : I) : (if i = j then (2 : ℝ) else 1) * ‖a j‖ ^ 2 =
      ‖a j‖ ^ 2 + (if j = i then ‖a j‖ ^ 2 else 0) := by
    by_cases h : i = j
    · subst j
      simp [two_mul]
    · simp [h, Ne.symm h]
  simp only [hCoeff, Finset.sum_add_distrib, Fintype.sum_ite_eq', directionLengthSq]

end NHBandPoisson

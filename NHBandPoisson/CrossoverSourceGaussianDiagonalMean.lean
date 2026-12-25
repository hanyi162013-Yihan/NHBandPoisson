module

public import NHBandPoisson.CrossoverSourceDiagonalProjection
public import NHBandPoisson.CrossoverFilteredCoordinateSumMoments
public import NHBandPoisson.CrossoverFrameFilteredTaylorVariance

/-! The actual diagonal correction of the filtered positive Gaussian
field has mean square of order one over the number of sites. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k L : ℕ}
local notation "F" => Fin (k + 1)
local notation "X" => (Fin L × GinibreHermitianComponent (k + 1) → ℝ)
local notation "μ" => Measure.pi (fun _ : Fin L × GinibreHermitianComponent (k + 1) ↦ gaussianReal 0 1)

set_option maxHeartbeats 2600000 in
theorem integrable_and_integral_norm_sq_crossoverSourceGaussianDiagonalMean_le
    (hL : 0 < L) (T : Finset ℕ) (w : ℕ → ℝ) :
    let D (x : X) := crossoverSourceDiagonalMean (crossoverFilteredFrameField T w x)
    Integrable (fun x ↦ ‖D x‖^2) μ ∧
      (∫ x, ‖D x‖^2 ∂μ) ≤
        ((k + 1 : ℕ) : ℝ) * (crossoverCyclicMonomialVarianceBound 1 * (∑ j ∈ T, |w j|)^2 / (L : ℝ)) := by
  intro D
  let e := (finRotate L).symm
  let u (a : F) : Fin 1 → GinibreHermitianComponent (k + 1) := fun _ ↦ Sum.inl a
  let V (a : F) (x : X) := ∑ i, crossoverFilteredCoordinate e T w x i (Sum.inl a)
  let C := crossoverCyclicMonomialVarianceBound 1 * (∑ j ∈ T, |w j|)^2
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLocal (a : F) (i : Fin L) (x : X) :
      crossoverCenteredFilteredCoordinateMonomial e T w (fun _ : Fin 1 ↦ 0) (u a) i x =
        crossoverFilteredCoordinate e T w x i (Sum.inl a) := by
    rw [crossoverCenteredFilteredCoordinateMonomial_eq_product_sub_mean, crossoverFilteredCoordinateMonomialMean_one,
      sub_zero, Fin.prod_univ_one, pow_zero, Equiv.Perm.one_apply]
  have hVar (a : F) : Integrable (fun x ↦ (V a x)^2) μ ∧
      (∫ x, (V a x)^2 ∂μ) ≤ (L : ℝ) * C := by
    refine ⟨?_, ?_⟩
    · simpa only [V, hLocal] using
        integrable_sq_sum_crossoverCenteredFilteredCoordinateMonomial e T w (fun _ : Fin 1 ↦ 0) (u a)
    · simpa only [V, C, hLocal, Fintype.card_fin, Nat.mul_one, mul_assoc] using
        integral_sq_sum_crossoverCenteredFilteredCoordinateMonomial_le e T w (fun _ : Fin 1 ↦ 0) (u a)
  have hD (x : X) : D x = Matrix.diagonal (fun a : F ↦ Complex.ofReal (V a x / (L : ℝ))) := by
    unfold D crossoverSourceDiagonalMean
    rfl
  let B (x : X) := ∑ a : F, (V a x / (L : ℝ))^2
  have hB : Integrable B μ := by
    simp only [B, div_pow]
    exact integrable_finsetSum _ fun a _ ↦ (hVar a).1.div_const _
  have hNonneg (x : X) : 0 ≤ B x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBound (x : X) : ‖D x‖^2 ≤ B x := by
    have h : ‖D x‖ ≤ Real.sqrt (B x) := by
      rw [hD, Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro a
      rw [Complex.norm_real, Real.norm_eq_abs]
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs, Real.sq_sqrt (hNonneg x)]
      change (V a x / (L : ℝ))^2 ≤ ∑ b : F, (V b x / (L : ℝ))^2
      exact Finset.single_le_sum (f := fun b : F ↦ (V b x / (L : ℝ))^2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (hNonneg x))
  have hCts : Continuous D := by
    rw [show D = fun x ↦ Matrix.diagonal (fun a : F ↦ Complex.ofReal (V a x / (L : ℝ))) from funext hD]
    apply continuous_matrix
    intro a b
    by_cases hab : a = b
    · subst b
      simp only [Matrix.diagonal_apply_eq]
      apply Complex.continuous_ofReal.comp
      unfold V crossoverFilteredCoordinate crossoverFilteredInnovation
      fun_prop
    · simp only [Matrix.diagonal_apply_ne _ hab]
      exact continuous_const
  have hInt : Integrable (fun x ↦ ‖D x‖^2) μ := hB.mono'
    (hCts.norm.pow 2).measurable.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hBound x)
  refine ⟨hInt, (integral_mono hInt hB hBound).trans ?_⟩
  unfold B
  simp only [div_pow]
  rw [integral_finsetSum _ (fun a _ ↦ (hVar a).1.div_const _)]
  simp_rw [integral_div]
  refine (Finset.sum_le_sum fun a _ ↦ div_le_div_of_nonneg_right (hVar a).2 (sq_nonneg _)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hLp.ne']
  rfl

end NHBandPoisson

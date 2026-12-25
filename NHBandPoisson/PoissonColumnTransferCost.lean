module

public import NHBandPoisson.RevisedCoreBlockEndpoint
public import NHBandPoisson.RevisedCoreShiftEndpoint

/-! Price of replacing both endpoint rows. The exceptional term stays
separate so the exponent in the ordinary-column estimate is preserved
on all length scales smaller than W². -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- Keep the exceptional tail and the ordinary mean separate. The same
estimate applies to a block ratio and a window ratio. -/
theorem poisson_column_transfer_cost {K A b x : ℝ} (hK : 0<K) (hA : 0<A)
    (hs : (W:ℝ)^2 ≤ Real.exp (b/2*W)) {Y Z : ℝ≥0∞}
    (hy : Y ≤ ENNReal.ofReal K * (ENNReal.ofReal K *
      (Z + ENNReal.ofReal ((W:ℝ)^2) * ENNReal.ofReal (Real.exp (-b*W)))))
    (hz : Z ≤ ENNReal.ofReal (A * Real.exp x)) :
    Y ≤ ENNReal.ofReal (K*(K*(A+1)) * (Real.exp x + Real.exp (-(b/2)*W))) := by
  have h : (W:ℝ)^2 * Real.exp (-b*W) ≤ Real.exp (-(b/2)*W) := by
    refine (mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  refine hy.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hz le_rfl) zero_le) zero_le).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (W:ℝ)^2),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hK.le,← ENNReal.ofReal_mul hK.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc K (K * _),mul_assoc K (A+1)]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply mul_le_mul_of_nonneg_left _ hK.le
  nlinarith only [h,Real.exp_pos x,mul_pos hA (Real.exp_pos (-(b/2)*W))]

/-- Convert a window-ratio estimate to the integrable, unnormalized
inverse-column estimate of (6.8). -/
theorem poisson_column_completion_mean (hW : 0 < W) (w : ℂ) (i : Site W n)
    (k : Fin n) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ X, ENNReal.ofReal (revisedCoreWindowQuot i k (revisedCoreCompletion w X))
      ∂openMatrixLaw W n) ≤ ENNReal.ofReal B) :
    Integrable (fun X ↦ ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖)
      (openMatrixLaw W n) ∧
    (∫ X, ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖ ∂openMatrixLaw W n) ≤
      Real.sqrt W * (3 * Real.sqrt 3 * B) := by
  let F (X : BandMatrix W n) := ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖
  let G (X : BandMatrix W n) := revisedCoreNorm (Function.Embedding.refl _) i k 0
    (revisedCoreCompletion w X)
  have he (X) : F X = Real.sqrt W * G X := by
    unfold G
    rw [revisedCoreNorm_open_eq,mul_div_cancel₀ _ (by positivity : Real.sqrt (W:ℝ) ≠ 0)]
    simp [F,revisedCoreInverseWindow,revisedCoreOpenWindow,revisedCoreColumn,shiftedBandMatrix]
  let μ := openMatrixLaw W n
  have hF : Measurable F :=
    ((measurable_revisedCoreInverseWindow i k).comp (measurable_revisedCoreCompletion W n w)).norm
  have h₀ : 0 ≤ᵐ[μ] F := .of_forall fun _ ↦ norm_nonneg _
  have hI : (∫⁻ X, ENNReal.ofReal (F X) ∂μ) ≤
      ENNReal.ofReal (Real.sqrt W * (3 * Real.sqrt 3 * B)) := by
    simp_rw [he,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hg := (revisedCore_source_integral hW w i k).trans
      (mul_le_mul_of_nonneg_left h zero_le)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * Real.sqrt 3)]
    exact mul_le_mul_of_nonneg_left hg zero_le
  have hi' : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h₀).mpr (hI.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_integral_eq_lintegral_ofReal hi' h₀).trans_le hI)⟩

end NHBandPoisson



module

public import NHBandPoisson.GaussianProjectiveChart
public import NHBandPoisson.UnitExponentialMoments

/-! The numerical factors in the Schur flag volume normalization. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

theorem unitCircularGaussian_norm_sq_moment (a : ℕ) :
    (∫⁻ z : ℂ, ENNReal.ofReal ((‖z‖ ^ 2) ^ a) ∂circularGaussian (1 / 2)) =
      (a.factorial : ℝ≥0∞) := by
  let g (t : ℝ) := ENNReal.ofReal (t ^ a)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hmap : (circularGaussian (1 / 2)).map (fun z : ℂ ↦ ‖z‖ ^ 2) = expMeasure 1 := by
    simpa using circularGaussian_map_norm_sq (σ := 1 / 2) (by norm_num)
  rw [← lintegral_unitExp_pow a, ← hmap]
  have hm : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
  exact (lintegral_map hg hm).symm

/-- The normalized affine chart of a Gaussian line in complex dimension
`a + 1` has density `a! / π^a` at its base point. -/
theorem gaussianProjectiveChartConstant_eq (a : ℕ) :
    gaussianProjectiveChartConstant a = ENNReal.ofReal ((a.factorial : ℝ) / Real.pi ^ a) := by
  let moment (z : ℂ) := ENNReal.ofReal ((‖z‖ ^ 2) ^ a)
  let radial (z : ℂ) := ENNReal.ofReal ((‖z‖ ^ 2) ^ a * Real.exp (-‖z‖ ^ 2))
  have hRadial : Measurable radial := by unfold radial; fun_prop
  have hMoment : Measurable moment := by unfold moment; fun_prop
  have h : (a.factorial : ℝ≥0∞) =
      ENNReal.ofReal Real.pi⁻¹ * projectiveRadialIntegral a 1 := by
    rw [← unitCircularGaussian_norm_sq_moment a]
    change (∫⁻ z, moment z ∂circularGaussian (1 / 2)) = _
    rw [circularGaussian_eq_withDensity (by norm_num : (1 / 2 : ℝ≥0) ≠ 0),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_circularGaussianDensity _) hMoment]
    simp only [Pi.mul_apply, circularGaussianDensity_half]
    unfold projectiveRadialIntegral
    simp only [one_mul]
    change (∫⁻ z, ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) * moment z) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, radial z
    rw [← lintegral_const_mul _ hRadial]
    apply lintegral_congr
    intro z
    dsimp only [radial,moment]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi⁻¹),
      mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    ring
  rw [gaussianProjectiveChartConstant,pow_succ,ENNReal.ofReal_mul (by positivity),
    mul_assoc,← h,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [inv_pow,div_eq_inv_mul]

/-- Product of the reciprocal projective chart constants in Proposition 10.2. -/
def schurFlagReferenceVolumeFactor (N k : ℕ) : ℝ :=
  ∏ j : Fin k, Real.pi ^ (N - (j.val + 1)) / ((N - (j.val + 1)).factorial : ℝ)

theorem ofReal_schurFlagReferenceVolumeFactor (N k : ℕ) :
    ENNReal.ofReal (schurFlagReferenceVolumeFactor N k) =
      ∏ j : Fin k, (gaussianProjectiveChartConstant (N - (j.val + 1)))⁻¹ := by
  rw [schurFlagReferenceVolumeFactor, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
  apply Finset.prod_congr rfl
  intro j _
  rw [gaussianProjectiveChartConstant_eq, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]

end NHBandPoisson

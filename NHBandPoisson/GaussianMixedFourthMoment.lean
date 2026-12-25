module

public import NHBandPoisson.GaussianFourthMoment

/-! The mixed fourth moment of a centered Gaussian pair follows
by applying the scalar fourth moment to the sum and difference. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

set_option maxHeartbeats 8500000 in
theorem integrable_and_integral_sq_mul_sq_of_centered_gaussian_pair
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hG : HasGaussianLaw (fun p ↦ (X p,Y p)) μ)
    (hX₀ : (∫ p, X p ∂μ) = 0) (hY₀ : (∫ p, Y p ∂μ) = 0) :
    Integrable (fun p ↦ (X p)^2*(Y p)^2) μ ∧
      (∫ p, (X p)^2*(Y p)^2 ∂μ) = variance X μ*variance Y μ+2*covariance X Y μ ^ 2 := by
  let A := X+Y
  let B := X-Y
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hX : HasGaussianLaw X μ := hG.map_fun P
  have hY : HasGaussianLaw Y μ := hG.map_fun Q
  have hA : HasGaussianLaw A μ := hG.map_fun (P+Q)
  have hB : HasGaussianLaw B μ := hG.map_fun (P-Q)
  have hA₀ : (∫ p, A p ∂μ) = 0 := by
    rw [show (∫ p, A p ∂μ) = (∫ p, X p ∂μ)+(∫ p, Y p ∂μ) from integral_add hX.integrable hY.integrable,
      hX₀,hY₀,add_zero]
  have hB₀ : (∫ p, B p ∂μ) = 0 := by
    rw [show (∫ p, B p ∂μ) = (∫ p, X p ∂μ)-(∫ p, Y p ∂μ) from integral_sub hX.integrable hY.integrable,
      hX₀,hY₀,sub_zero]
  let Z (p : Ω) := (X p)^2*(Y p)^2
  have hXF := integrable_four_of_hasGaussianLaw hX
  have hYF := integrable_four_of_hasGaussianLaw hY
  have hAF := integrable_four_of_hasGaussianLaw hA
  have hBF := integrable_four_of_hasGaussianLaw hB
  have hZ : Integrable Z μ := by
    have hI : Integrable (fun p ↦ ((X p)^4+(Y p)^4)/2) μ := (hXF.add hYF).div_const _
    refine hI.mono' ((hX.aemeasurable.pow_const 2).mul (hY.aemeasurable.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards with p
    rw [show ‖Z p‖ = Z p from Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp [Z]
    nlinarith [sq_nonneg ((X p)^2-(Y p)^2)]
  refine ⟨hZ,?_⟩
  let F (p : Ω) := (A p)^4+(B p)^4
  let G (p : Ω) := 2*(X p)^4+2*(Y p)^4
  have hFG (p : Ω) : F p-G p = 12*Z p := by
    dsimp [F,G,Z,A,B]
    ring
  have hFI : Integrable F μ := hAF.add hBF
  have hGI : Integrable G μ := (hXF.const_mul _).add (hYF.const_mul _)
  have hEq : 12*(∫ p, Z p ∂μ) = (∫ p, F p ∂μ)-(∫ p, G p ∂μ) := by
    rw [← integral_const_mul]
    exact (integral_congr_ae (Eventually.of_forall fun p ↦ (hFG p).symm)).trans (integral_sub hFI hGI)
  have hFI' : (∫ p, F p ∂μ) = 3*(variance A μ)^2+3*(variance B μ)^2 := by
    calc
      _ = (∫ p, (A p)^4 ∂μ)+(∫ p, (B p)^4 ∂μ) := integral_add hAF hBF
      _ = _ := by rw [integral_four_of_hasGaussianLaw_mean_zero hA hA₀,
        integral_four_of_hasGaussianLaw_mean_zero hB hB₀]
  have hGI' : (∫ p, G p ∂μ) = 2*(3*(variance X μ)^2)+2*(3*(variance Y μ)^2) := by
    calc
      _ = (∫ p, 2*(X p)^4 ∂μ)+(∫ p, 2*(Y p)^4 ∂μ) := integral_add (hXF.const_mul _) (hYF.const_mul _)
      _ = _ := by rw [integral_const_mul,integral_const_mul,
        integral_four_of_hasGaussianLaw_mean_zero hX hX₀,integral_four_of_hasGaussianLaw_mean_zero hY hY₀]
  rw [hFI',hGI',show variance A μ = _ from variance_add hX.memLp_two hY.memLp_two,
    show variance B μ = _ from variance_sub hX.memLp_two hY.memLp_two] at hEq
  change (∫ p, Z p ∂μ) = _
  linear_combination hEq/12

end NHBandPoisson

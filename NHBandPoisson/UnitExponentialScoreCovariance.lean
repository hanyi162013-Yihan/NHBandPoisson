module

public import NHBandPoisson.UnitExponentialScoreSecondMoment
public import NHBandPoisson.WeightedProductCovariance

/-! Square-root sample normalization preserves the covariance
of any two centered square-integrable exponential scores. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem integral_unitExpScoreLinearFluctuation_mul {f g : ℝ → ℝ} {W : ℕ}
    (hW : 0 < W) (hf : Measurable f) (hg : Measurable g)
    (hf₂ : MemLp f 2 (expMeasure 1)) (hg₂ : MemLp g 2 (expMeasure 1))
    (hf₀ : (∫ x, f x ∂expMeasure 1) = 0) (hg₀ : (∫ x, g x ∂expMeasure 1) = 0) :
    (∫ x, unitExpScoreLinearFluctuation f W x * unitExpScoreLinearFluctuation g W x ∂unitExpSample W) =
      ∫ x, f x * g x ∂expMeasure 1 := by
  let w : Fin W → ℝ := fun _ ↦ (Real.sqrt (W : ℝ))⁻¹
  let μ := expMeasure 1
  let ν := Measure.pi (fun _ : Fin W ↦ μ)
  have hw : 0 < (W : ℝ) := by exact_mod_cast hW
  have hWsum : (∑ i, w i * w i) = 1 := by
    simp only [← pow_two, w, inv_pow, Real.sq_sqrt hw.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hw.ne'
  simp only [unitExpScoreLinearFluctuation_eq_weighted]
  change (∫ x, weightedProductSum w f x * weightedProductSum w g x ∂ν) = _
  have h := covariance_weightedProductSum μ w w hf hg hf₂ hg₂
  rw [hWsum, one_mul, covariance_eq_sub (memLp_weightedProductSum_two μ w hf₂)
    (memLp_weightedProductSum_two μ w hg₂), covariance_eq_sub hf₂ hg₂] at h
  change (∫ x, weightedProductSum w f x * weightedProductSum w g x ∂ν) -
      (∫ x, weightedProductSum w f x ∂ν) * (∫ x, weightedProductSum w g x ∂ν) =
    (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) at h
  rw [integral_weightedProductSum μ w hf₂, integral_weightedProductSum μ w hg₂, hf₀, hg₀,
    mul_zero, mul_zero, sub_zero, sub_zero] at h
  exact h

end NHBandPoisson

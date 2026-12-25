module

public import NHBandPoisson.NonnegativeIndependentSumLaw
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaLaw

/-! A positive gamma series with summable mean has an exact product
Laplace transform for arbitrary positive shape and scale sequences. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

def gammaProbabilityMeasure (a θ : ℝ) (ha : 0 < a) (hθ : 0 < θ) : ProbabilityMeasure ℝ :=
  ⟨gammaMeasure a θ⁻¹,isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hθ)⟩

theorem integrable_id_gammaProbabilityMeasure
    {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    Integrable id (gammaProbabilityMeasure a θ ha hθ : Measure ℝ) := by
  have h := integrable_realShapeGamma_pow ha (inv_pos.mpr hθ) 1
  change Integrable (fun x : ℝ ↦ x) (gammaMeasure a θ⁻¹)
  simpa only [pow_one] using h

theorem integral_id_gammaProbabilityMeasure
    {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    (∫ t, t ∂(gammaProbabilityMeasure a θ ha hθ : Measure ℝ)) = a*θ :=
  (integral_realShapeGamma_one_two_three ha hθ).1

def independentGammaSeriesLaw (a θ : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (hθ : ∀ k, 0 < θ k) : ProbabilityMeasure ℝ :=
  nonnegativeIndependentSumLaw (fun k ↦ gammaProbabilityMeasure (a k) (θ k) (ha k) (hθ k))

theorem ae_independentGammaSeriesLaw_nonneg (a θ : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (hθ : ∀ k, 0 < θ k) :
    ∀ᵐ x ∂(independentGammaSeriesLaw a θ ha hθ : Measure ℝ), 0 ≤ x :=
  ae_nonnegativeIndependentSumLaw_nonneg _

theorem integrable_id_and_mean_independentGammaSeriesLaw
    (a θ : ℕ → ℝ) (ha : ∀ k, 0 < a k) (hθ : ∀ k, 0 < θ k)
    (hS : Summable (fun k ↦ a k*θ k)) :
    let P := (independentGammaSeriesLaw a θ ha hθ : Measure ℝ)
    Integrable id P ∧ (∫ t, t ∂P) = ∑' k : ℕ, a k*θ k := by
  intro P
  let R (k : ℕ) := gammaProbabilityMeasure (a k) (θ k) (ha k) (hθ k)
  have h (k : ℕ) : (∫ t, t ∂(R k : Measure ℝ)) = a k*θ k := integral_id_gammaProbabilityMeasure (ha k) (hθ k)
  have hS' : Summable (fun k ↦ ∫ t, t ∂(R k : Measure ℝ)) := hS.congr fun k ↦ (h k).symm
  obtain ⟨hI,hM⟩ := integrable_id_and_mean_nonnegativeIndependentSumLaw R
    (fun k ↦ ae_realShapeGamma_nonneg _ _) (fun k ↦ integrable_id_gammaProbabilityMeasure (ha k) (hθ k)) hS'
  simp_rw [h] at hM
  exact ⟨hI,hM⟩

theorem integral_exp_neg_mul_independentGammaSeriesLaw
    (a θ : ℕ → ℝ) (ha : ∀ k, 0 < a k) (hθ : ∀ k, 0 < θ k)
    (hS : Summable (fun k ↦ a k*θ k)) {u : ℝ} (hu : 0 ≤ u) :
    (∫ t, Real.exp (-u*t) ∂(independentGammaSeriesLaw a θ ha hθ : Measure ℝ)) =
      Real.exp (-(∑' k : ℕ, a k*Real.log (1+u*θ k))) := by
  let R (k : ℕ) := gammaProbabilityMeasure (a k) (θ k) (ha k) (hθ k)
  let b (k : ℕ) := a k*Real.log (1+u*θ k)
  have h (k : ℕ) : (∫ t, t ∂(R k : Measure ℝ)) = a k*θ k := integral_id_gammaProbabilityMeasure (ha k) (hθ k)
  have hS' : Summable (fun k ↦ ∫ t, t ∂(R k : Measure ℝ)) := hS.congr fun k ↦ (h k).symm
  have hL := tendsto_nonnegativeIndependentSumLaw_laplace_product R
    (fun k ↦ ae_realShapeGamma_nonneg _ _) (fun k ↦ integrable_id_gammaProbabilityMeasure (ha k) (hθ k)) hS' hu
  have hb : Summable b := by
    refine (hS.mul_left u).of_nonneg_of_le (fun k ↦ ?_) fun k ↦ ?_
    · exact mul_nonneg (ha k).le (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hu (hθ k).le)))
    · have hp : 0 < 1+u*θ k := by positivity [hθ k]
      have he := Real.log_le_sub_one_of_pos hp
      have h := mul_le_mul_of_nonneg_left he (ha k).le
      unfold b
      linarith [show a k*(1+u*θ k-1) = u*(a k*θ k) by ring]
  have hΓ (k : ℕ) : (∫ t, Real.exp (-u*t) ∂(R k : Measure ℝ)) = Real.exp (-b k) := by
    change (∫ t, Real.exp (-u*t) ∂gammaMeasure (a k) (θ k)⁻¹) =
      Real.exp (-(a k*Real.log (1+u*θ k)))
    simpa only [neg_mul] using integral_exp_neg_mul_realShapeGamma_scale (ha k) (hθ k) hu
  simp_rw [hΓ,← Real.exp_sum,Finset.sum_neg_distrib] at hL
  exact tendsto_nhds_unique hL (Real.continuous_exp.continuousAt.tendsto.comp hb.hasSum.tendsto_sum_nat.neg)

end NHBandPoisson

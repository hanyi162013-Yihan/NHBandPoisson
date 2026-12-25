module

public import PeriodicBands.IndependentReplicaSampling

/-! # Exponential bound for each selector cross-term of a bounded quadratic form -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem bounded_selector_cross_exponential_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0)
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef)
    (σ : ι → Bool) (s : ℝ) (hs : M ^ 4 * s ^ 2 / 2 ≤ 1 / 4) :
    Integrable (fun x : ι → ℝ => Real.exp (s * selectorCrossSum (fun i j => H i j * x i * x j) σ))
      (Measure.pi μ) ∧
    (∫ x : ι → ℝ, Real.exp (s * selectorCrossSum (fun i j => H i j * x i * x j) σ) ∂Measure.pi μ) ≤
      Real.exp (2 * M ^ 4 * s ^ 2 * H.trace) := by
  let F : (ι → ℝ) → ℝ := fun x => Real.exp (s * selectorCrossSum (fun i j => H i j * x i * x j) σ)
  have hMeas : StronglyMeasurable F := by
    apply Continuous.stronglyMeasurable
    dsimp only [F, selectorCrossSum]
    fun_prop
  have hMP := selectorReplicaSample_measurePreserving μ σ
  have hBi := bounded_independent_bilinear_exponential_bound μ μ hM hBound hBound hMean hMean
    (selectorCrossMatrix H σ) (selectorCrossMatrix_gram_contraction H hH hIH σ) s hs
  have hInt : Integrable F (Measure.pi μ) := by
    apply (hMP.integrable_comp hMeas.aestronglyMeasurable).mp
    simpa only [Function.comp_def, F, selector_cross_replica_identity] using hBi.1
  have hIntegral := EllipticLaw.integral_comp_measurePreserving hMP hMeas.aestronglyMeasurable
  refine ⟨hInt, ?_⟩
  change (∫ x, F x ∂Measure.pi μ) ≤ _
  rw [← hIntegral]
  simp only [F, selector_cross_replica_identity]
  apply hBi.2.trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (selectorCrossMatrix_frobenius_le_trace H hH hIH σ) (by positivity)

end PeriodicBands

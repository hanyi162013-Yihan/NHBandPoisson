module

public import NHBandPoisson.OpenPathFlatLinearTiltedCubeTail

/-! A square-integrable weight preserves the Gaussian cutoff estimate
after replacing the tail probability by its square root. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem openPathFlatGaussian_weighted_setIntegral_le {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n : ℕ} {U : Set (Fin (n + 1) → ℝ)} (hU : MeasurableSet U)
    {ψ : (Fin (n + 1) → ℝ) → ℝ} (hψ : Measurable ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    (hψ₂ : Integrable (fun x ↦ ψ x ^ 2)
      ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp))) :
    let g := openPathFlatGaussianWeight (n := n) q
    let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
    Integrable (fun x ↦ g x * ψ x) ∧
      (∫ x in U, g x * ψ x) / (∫ x, g x) ≤
        Real.sqrt (μ.real U) * Real.sqrt (∫ x, ψ x ^ 2 ∂μ) := by
  intro g μ
  have hgM := measurable_openPathFlatGaussianWeight q n
  have hgI := integrable_openPathFlatGaussianWeight hq hq' n
  have hg₀ (x : Fin (n + 1) → ℝ) : 0 < g x := Real.exp_pos _
  have hμ : μ = (normalizedPositiveDensityLaw volume g hgM hgI hg₀ : Measure _) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq' n hgI
  let _ : IsProbabilityMeasure μ := hμ ▸ inferInstance
  have hψLp : MemLp ψ 2 μ := (memLp_two_iff_integrable_sq hψ.aestronglyMeasurable).mpr hψ₂
  have hψI : Integrable ψ μ := hψLp.integrable (by norm_num)
  refine ⟨(integrable_mul_normalizedPositiveDensityLaw volume hgM hgI hg₀ (hμ ▸ hψI)).1, ?_⟩
  have hOne : MemLp (fun _ : Fin (n + 1) → ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict U) :=
    memLp_const _
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all (μ.restrict U) fun _ ↦ zero_le_one) (ae_of_all (μ.restrict U) hψ₀) hOne
    (show MemLp ψ (ENNReal.ofReal 2) (μ.restrict U) from by simpa using hψLp.restrict U)
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, measureReal_restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow] at hCS
  have hEx : (∫ x in U, ψ x ∂μ) = (∫ x in U, g x * ψ x) / (∫ x, g x) := by
    have h := integral_normalizedPositiveDensityLaw_eq_div volume hgM hgI hg₀ (U.indicator ψ)
    rw [← hμ, integral_indicator hU] at h
    have he : (fun x ↦ g x * U.indicator ψ x) = U.indicator (fun x ↦ g x * ψ x) := by
      funext x
      by_cases hx : x ∈ U <;> simp [hx]
    rw [he, integral_indicator hU] at h
    exact h
  rw [← hEx]
  refine hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  exact setIntegral_le_integral hψ₂ (ae_of_all _ fun _ ↦ sq_nonneg _)

end NHBandPoisson

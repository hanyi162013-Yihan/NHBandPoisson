module

public import NHBandPoisson.GaussianMatrixMomentEnvelope
public import NHBandPoisson.OpenPathFlatGaussianInnovation

/-! The fourth powers in a clipped gradient have an exponential moment
whose rate is proportional to path length. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem exists_openPathFlatGaussian_exp_sum_clippedFourthPower_le {q : ℝ}
    (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ K > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ (n : ℕ) {T b : ℝ},
      0 ≤ T → 0 ≤ b → 4 * b * T ^ 3 * K ≤ 1 →
      let μ := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
      let f (x : Fin (n + 1) → ℝ) := Real.exp (b * ∑ i, (min |x i| T) ^ 4)
      Integrable f μ ∧ (∫ x, f x ∂μ) ≤ Real.exp (D * b * ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨K, hK, hA⟩ := exists_openPathFlatPrecision_inverse_innovation hq hq'
  obtain ⟨D, hD, hBound⟩ := exists_gaussianMatrixImage_exp_sum_clippedFourthPower_le hK
  refine ⟨K, hK, D, hD, ?_⟩
  intro n T b hT hb hSmall μ f
  obtain ⟨A, hCov, hCol, hRow⟩ := hA n
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let ν := openPathFlatQuadraticIncrementLaw q 1 n
  have hν : (stdGaussian E).map (rectangularEuclideanLinear A) = ν := by
    rw [map_stdGaussian_rectangularEuclideanLinear A]
    change multivariateGaussian 0 (A * Aᵀ) = ν
    unfold ν openPathFlatQuadraticIncrementLaw
    rw [hCov, inv_one, one_smul]
  have h := hBound A hCol hRow hT hb hSmall
  rw [hν, Fintype.card_fin] at h
  let R := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
  have hM : Measurable R := R.measurable
  have hf : Measurable f := by unfold f; fun_prop
  change Integrable f (ν.map R) ∧ (∫ x, f x ∂ν.map R) ≤ _
  rw [integrable_map_measure hf.aestronglyMeasurable hM.aemeasurable, integral_map hM.aemeasurable hf.aestronglyMeasurable]
  exact h

end NHBandPoisson

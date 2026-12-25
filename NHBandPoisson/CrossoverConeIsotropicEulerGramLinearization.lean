module

public import NHBandPoisson.CrossoverConeEulerHermitianReadout
public import NHBandPoisson.CrossoverConeScaledFactorExpansion

/-! The isotropic factor uses the same Euler Gaussian coordinates,
with a globally quadratic Gram remainder. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

def crossoverConeIsotropicEulerFactorReadout (k : ℕ) {t : ℝ} (ht : 0 < t) (u : E[k+1]) :
    M[k+1] :=
  crossoverConeIsotropicGaussianFactor k ht (crossoverConeEulerHermitianReadout k u)

theorem measurable_crossoverConeIsotropicEulerFactorReadout (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Measurable (crossoverConeIsotropicEulerFactorReadout k ht) :=
  (measurable_crossoverConeIsotropicGaussianFactor k ht).comp (measurable_crossoverConeEulerHermitianReadout k)

theorem map_crossoverConeStandardEulerGaussian_isotropicFactor (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (crossoverConeStandardEulerGaussian (k+1)).map (crossoverConeIsotropicEulerFactorReadout k ht) =
      crossoverConeIsotropicGaussianFactorLaw k ht := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change (crossoverConeStandardEulerGaussian (k+1) : Measure E[k+1]).map
    (crossoverConeIsotropicGaussianFactor k ht ∘ crossoverConeEulerHermitianReadout k) =
      (crossoverCompactHermitianGaussian (k+1) 1).map (crossoverConeIsotropicGaussianFactor k ht)
  rw [← Measure.map_map (measurable_crossoverConeIsotropicGaussianFactor k ht)
    (measurable_crossoverConeEulerHermitianReadout k),map_crossoverConeStandardEulerGaussian_hermitian]

theorem crossoverConeIsotropicEulerFactorReadout_gram (k : ℕ) {t : ℝ} (ht : 0 < t) (u : E[k+1]) :
    crossoverConeGramReadout (crossoverConeIsotropicEulerFactorReadout k ht u) =
      crossoverConeIsotropicGaussianStep t (crossoverConeEulerHermitianReadout k u) :=
  crossoverPositiveConeCholeskyFactor_gram k
    ⟨_,posDef_crossoverConeIsotropicGaussianStep k _ ht⟩

theorem crossoverConeIsotropicEulerFactorReadout_lower_and_realDiag (k : ℕ) {t : ℝ} (ht : 0 < t) (u : E[k+1]) :
    (crossoverConeIsotropicEulerFactorReadout k ht u).IsLowerTriangular ∧
      ∀ i, star (crossoverConeIsotropicEulerFactorReadout k ht u i i) =
        crossoverConeIsotropicEulerFactorReadout k ht u i i := by
  let H := crossoverConeEulerHermitianReadout k u
  let P : CrossoverPositiveCone (k+1) :=
    ⟨crossoverConeIsotropicGaussianStep t H,posDef_crossoverConeIsotropicGaussianStep k H ht⟩
  let p := (crossoverPositiveConeCholeskyChart k).symm P
  obtain ⟨hL,hD⟩ := crossoverCholeskyStateFromEndpoints_lower_and_diag k p
  refine ⟨hL,?_⟩
  intro i
  change star ((crossoverCholeskyStateFromEndpoints k p).2 i i) = (crossoverCholeskyStateFromEndpoints k p).2 i i
  rw [hD i,Complex.star_def,Complex.conj_ofReal]

theorem frobenius_norm_crossoverConeEulerHermitianReadout (k : ℕ) (u : E[k+1]) :
    ‖crossoverConeEulerHermitianReadout k u‖ = ‖u‖ := by
  have h := crossoverConeMatrixFrobeniusNormSq_eulerHermitianReadout k u
  change ‖crossoverConeEulerHermitianReadout k u‖^2 = ‖u‖^2 at h
  have hs := congrArg Real.sqrt h
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hs

set_option maxHeartbeats 1700000 in
theorem frobenius_norm_crossoverConeIsotropicEulerFactorReadout_gram_sub_tangent_le (k : ℕ)
    {t : ℝ} (ht : 0 < t) (u : E[k+1]) :
    ‖crossoverConeGramReadout (crossoverConeIsotropicEulerFactorReadout k ht u)-1-
        Real.sqrt t • crossoverConeEulerHermitianReadout k u‖ ≤
      t*((‖u‖^2)/4+((k+1:ℕ):ℝ)/4*‖(1:M[k+1])‖) := by
  let H := crossoverConeEulerHermitianReadout k u
  let Q := ((1/4:ℝ) • (H*H)+(((k+1:ℕ):ℝ)/4) • (1:M[k+1]))
  rw [crossoverConeIsotropicEulerFactorReadout_gram,
    crossoverConeIsotropicGaussianStep_eq_scaled ht.le _ (isHermitian_crossoverConeEulerHermitianReadout k u)]
  change ‖(Real.sqrt t • H+(Real.sqrt t)^2 • Q)-Real.sqrt t • H‖ ≤ _
  rw [add_sub_cancel_left,Real.sq_sqrt ht.le,norm_smul,Real.norm_of_nonneg ht.le]
  apply mul_le_mul_of_nonneg_left _ ht.le
  unfold Q
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),
    Real.norm_of_nonneg (by positivity : 0 ≤ ((k+1:ℕ):ℝ)/4)]
  have hH := frobenius_norm_mul H H
  change ‖H*H‖ ≤ ‖crossoverConeEulerHermitianReadout k u‖ * ‖crossoverConeEulerHermitianReadout k u‖ at hH
  rw [frobenius_norm_crossoverConeEulerHermitianReadout] at hH
  have hTerm := mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ) ≤ 1/4)
  apply add_le_add _ le_rfl
  exact hTerm.trans_eq (by ring)

end NHBandPoisson

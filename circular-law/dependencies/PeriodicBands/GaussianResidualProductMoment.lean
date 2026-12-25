module

public import PeriodicBands.GaussianFreshResidualMoment
public import PeriodicBands.GramSchmidtMeasurable
public import PeriodicBands.GramSchmidtSnoc
public import PeriodicBands.ConditionalPositiveMoment
public import PeriodicBands.FiniteColumnSnocLaw

/-! # Chronological inverse-volume moments under the actual Gaussian column law -/

@[expose] public section
noncomputable section
open MeasureTheory InnerProductSpace
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 3000000

theorem standard_complex_gaussian_residual_product_inverse_moment (d n : ℕ) (hn : n ≤ d) :
    Integrable (fun v : Fin n → EuclideanSpace ℂ (Fin d) => ∏ i, ‖gramSchmidt ℂ v i‖⁻¹)
      (Measure.pi (fun _ : Fin n => standardComplexGaussian d)) ∧
    (∫ v : Fin n → EuclideanSpace ℂ (Fin d), (∏ i, ‖gramSchmidt ℂ v i‖⁻¹)
      ∂Measure.pi (fun _ : Fin n => standardComplexGaussian d)) ≤
      ∏ i : Fin n, ((1 + Real.exp 1) / Real.sqrt (d - i.val : ℕ)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact ⟨integrable_const _, by simp⟩
  | succ n ih =>
    have hnlt : n < d := by omega
    have hOld := ih (by omega)
    let μ := Measure.pi (fun _ : Fin n => standardComplexGaussian d)
    let ν := standardComplexGaussian d
    let A : (Fin n → EuclideanSpace ℂ (Fin d)) → ℝ := fun v => ∏ i, ‖gramSchmidt ℂ v i‖⁻¹
    let B : (Fin (n + 1) → EuclideanSpace ℂ (Fin d)) → ℝ := fun v => ∏ i, ‖gramSchmidt ℂ v i‖⁻¹
    let c := (1 + Real.exp 1) / Real.sqrt (d - n : ℕ)
    have hAm : Measurable A := gramSchmidt_inverse_norm_product_measurable
    have hBm : Measurable B := gramSchmidt_inverse_norm_product_measurable
    have hSnoc := finite_column_snoc_measurePreserving ν n
    let F : (Fin n → EuclideanSpace ℂ (Fin d)) × EuclideanSpace ℂ (Fin d) → ℝ :=
      fun p => B (Fin.snoc p.1 p.2)
    have hFm : Measurable F := hBm.comp hSnoc.measurable
    have hFormula (v : Fin n → EuclideanSpace ℂ (Fin d)) (x : EuclideanSpace ℂ (Fin d)) :
        F (v, x) = A v * ‖(Submodule.span ℂ (Set.range v))ᗮ.starProjection x‖⁻¹ :=
      gramSchmidt_inverse_norm_product_snoc v x
    have hNonneg (p) : 0 ≤ F p := Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (norm_nonneg _))
    have hAi : Integrable A μ := hOld.1
    have hIndependent : ∀ᵐ v ∂μ, LinearIndependent ℂ v :=
      standard_complex_gaussian_columns_independent_ae hnlt.le
    have hSec : ∀ᵐ v ∂μ, Integrable (fun x => F (v, x)) ν := by
      filter_upwards [hIndependent] with v hv
      simp_rw [hFormula]
      exact (standard_complex_gaussian_fresh_residual_inverse_moment v hv hnlt).1.const_mul _
    have hMean : ∀ᵐ v ∂μ, (∫ x, F (v, x) ∂ν) ≤ c * A v := by
      filter_upwards [hIndependent] with v hv
      simp_rw [hFormula]
      rw [integral_const_mul]
      have h := (standard_complex_gaussian_fresh_residual_inverse_moment v hv hnlt).2
      have hA : 0 ≤ A v := Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (norm_nonneg _))
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left h hA
    have hJoint := conditional_nonnegative_moment μ ν hFm hNonneg hAi hSec hMean
    have hBi : Integrable B (Measure.pi (fun _ : Fin (n + 1) => ν)) :=
      (hSnoc.integrable_comp hBm.aestronglyMeasurable).mp hJoint.1
    refine ⟨hBi, ?_⟩
    have hEq : (∫ v, B v ∂Measure.pi (fun _ : Fin (n + 1) => ν)) = ∫ p, F p ∂μ.prod ν :=
      (EllipticLaw.integral_comp_measurePreserving hSnoc hBm.aestronglyMeasurable).symm
    change (∫ v, B v ∂Measure.pi (fun _ : Fin (n + 1) => ν)) ≤ _
    rw [hEq]
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    have hBound := hJoint.2.trans (mul_le_mul_of_nonneg_left hOld.2 hc)
    rw [Fin.prod_univ_castSucc]
    simpa only [Fin.val_castSucc, Fin.val_last, mul_comm, c] using hBound

end PeriodicBands

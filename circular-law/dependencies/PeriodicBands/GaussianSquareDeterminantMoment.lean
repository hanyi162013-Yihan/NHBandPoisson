module

public import PeriodicBands.GaussianResidualProductMoment
public import PeriodicBands.GramSchmidtDeterminantProduct
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! # An inverse absolute determinant moment for the actual square Gaussian matrix -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory InnerProductSpace Module
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem complex_frame_square_det_residual_product {n : ℕ}
    (v : Fin n → EuclideanSpace ℂ (Fin n)) (hv : LinearIndependent ℂ v) :
    ‖(complexFrameColumnEquiv n n v).det‖ = ∏ i, ‖gramSchmidt ℂ v i‖ := by
  have h := orthonormal_basis_det_residual_product (EuclideanSpace.basisFun (Fin n) ℂ) v hv
  have hMat : (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix v = complexFrameColumnEquiv n n v := by
    ext i j
    rfl
  rwa [Basis.det_apply, hMat] at h

theorem gaussian_square_residual_scale_product (n : ℕ) :
    (∏ i : Fin n, ((1 + Real.exp 1) / Real.sqrt (n - i.val : ℕ))) =
      (1 + Real.exp 1) ^ n / Real.sqrt (n.factorial : ℝ) := by
  have hNat : (∏ i : Fin n, (n - i.val)) = n.factorial := by
    rw [Fin.prod_univ_eq_prod_range, ← Nat.descFactorial_eq_prod_range]
    exact Nat.descFactorial_self n
  have hReal : (∏ i : Fin n, ((n - i.val : ℕ) : ℝ)) = (n.factorial : ℝ) := by exact_mod_cast hNat
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg _), hReal]

theorem complex_gaussian_square_inverse_determinant_moment (n : ℕ) :
    Integrable (fun Y : Matrix (Fin n) (Fin n) ℂ => ‖Y.det‖⁻¹) (complexGaussianMatrixLaw n n) ∧
      (∫ Y, ‖Y.det‖⁻¹ ∂complexGaussianMatrixLaw n n) ≤
        (1 + Real.exp 1) ^ n / Real.sqrt (n.factorial : ℝ) := by
  have h := standard_complex_gaussian_residual_product_inverse_moment n n le_rfl
  have hAE : (fun v : Fin n → EuclideanSpace ℂ (Fin n) => ‖(complexFrameColumnEquiv n n v).det‖⁻¹)
      =ᵐ[Measure.pi (fun _ : Fin n => standardComplexGaussian n)]
        (fun v => ∏ i, ‖gramSchmidt ℂ v i‖⁻¹) := by
    filter_upwards [standard_complex_gaussian_columns_independent_ae (le_refl n)] with v hv
    rw [complex_frame_square_det_residual_product v hv, Finset.prod_inv_distrib]
  have hMeas : Measurable (fun Y : Matrix (Fin n) (Fin n) ℂ => ‖Y.det‖⁻¹) := by fun_prop
  have hMP := complex_frame_columns_measurePreserving n n
  have hInt : Integrable (fun Y : Matrix (Fin n) (Fin n) ℂ => ‖Y.det‖⁻¹) (complexGaussianMatrixLaw n n) :=
    (hMP.integrable_comp hMeas.aestronglyMeasurable).mp (h.1.congr hAE.symm)
  refine ⟨hInt, ?_⟩
  rw [← EllipticLaw.integral_comp_measurePreserving hMP hMeas.aestronglyMeasurable,
    integral_congr_ae hAE, ← gaussian_square_residual_scale_product]
  exact h.2

end PeriodicBands

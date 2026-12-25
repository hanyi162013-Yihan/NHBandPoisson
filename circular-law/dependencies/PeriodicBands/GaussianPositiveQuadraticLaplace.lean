module

public import PeriodicBands.GaussianSpectralQuadraticBound
public import Mathlib.Analysis.Real.Sqrt

/-! # Exact negative Gaussian quadratic moments and the dimension-free trace bound -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators RealInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem gaussian_diagonal_negative_quadratic_integral {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    Integrable (fun x : ι → ℝ => Real.exp (∑ i, -(c i) * x i ^ 2))
      (Measure.pi (fun _ => gaussianReal 0 1)) ∧
      (∫ x : ι → ℝ, Real.exp (∑ i, -(c i) * x i ^ 2) ∂Measure.pi (fun _ => gaussianReal 0 1)) =
        ∏ i, (Real.sqrt (1 + 2 * c i))⁻¹ := by
  have hHalf (i : ι) : -(c i) < 1 / 2 := by linarith [hc i]
  have hInt := Integrable.fintype_prod (fun i => gaussian_quadratic_exponential_integrable (hHalf i))
  refine ⟨by simpa only [Real.exp_sum] using hInt, ?_⟩
  rw [show (fun x : ι → ℝ => Real.exp (∑ i, -(c i) * x i ^ 2)) =
    (fun x => ∏ i, Real.exp (-(c i) * x i ^ 2)) by ext x; rw [Real.exp_sum]]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Real.exp (-(c i) * x ^ 2))]
  apply Finset.prod_congr rfl
  intro i hi
  convert gaussian_quadratic_integral_formula (hHalf i) using 1 <;> congr 2 <;> ring

theorem nonnegative_sum_product_lower {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    1 + ∑ i ∈ s, c i ≤ ∏ i ∈ s, (1 + c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hci := hc i (Finset.mem_insert_self _ _)
    have hcs : ∀ j ∈ s, 0 ≤ c j := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hSum := Finset.sum_nonneg hcs
    have hOld := ih hcs
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hMul := mul_le_mul_of_nonneg_left hOld (show 0 ≤ 1 + c i by linarith)
    nlinarith

theorem gaussian_positive_quadratic_laplace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x => Real.exp (-a * realMatrixQuadratic H x)) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ x, Real.exp (-a * realMatrixQuadratic H x) ∂stdGaussian (EuclideanSpace ℝ ι)) =
        (Real.sqrt (∏ i, (1 + 2 * a * hH.isHermitian.eigenvalues i)))⁻¹ ∧
      (∫ x, Real.exp (-a * realMatrixQuadratic H x) ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
        (Real.sqrt (1 + 2 * a * H.trace))⁻¹ := by
  let b := hH.isHermitian.eigenvectorBasis
  have hCoeff (i : ι) : 0 ≤ a * hH.isHermitian.eigenvalues i := mul_nonneg ha (hH.eigenvalues_nonneg i)
  have hDiag := gaussian_diagonal_negative_quadratic_integral (fun i => a * hH.isHermitian.eigenvalues i) hCoeff
  have hMP : MeasurePreserving (fun y : ι → ℝ => ∑ i, y i • b i)
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨by fun_prop, (stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  have hMeas : AEStronglyMeasurable (fun x => Real.exp (-a * realMatrixQuadratic H x))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (continuous_const.mul (realMatrixQuadratic_continuous H)).rexp.measurable.aestronglyMeasurable
  have hInt : Integrable (fun y : ι → ℝ => Real.exp (-a * realMatrixQuadratic H (∑ i, y i • b i)))
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
    simpa only [b, real_quadratic_in_eigenbasis, Finset.mul_sum, neg_mul, mul_assoc] using hDiag.1
  have hIntegral := EllipticLaw.integral_comp_measurePreserving hMP hMeas
  have hEq : (∫ x, Real.exp (-a * realMatrixQuadratic H x) ∂stdGaussian (EuclideanSpace ℝ ι)) =
      (Real.sqrt (∏ i, (1 + 2 * a * hH.isHermitian.eigenvalues i)))⁻¹ := by
    rw [← hIntegral]
    have hD : (∫ y : ι → ℝ, Real.exp (-a * realMatrixQuadratic H (∑ i, y i • b i))
        ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) =
        ∏ i, (Real.sqrt (1 + 2 * a * hH.isHermitian.eigenvalues i))⁻¹ := by
      simpa only [b, real_quadratic_in_eigenbasis, Finset.mul_sum, neg_mul, mul_assoc] using hDiag.2
    rw [hD, Finset.prod_inv_distrib, ← Real.sqrt_prod Finset.univ]
    intro i hi
    exact add_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha) (hH.eigenvalues_nonneg i))
  refine ⟨(hMP.integrable_comp hMeas).mp hInt, hEq, ?_⟩
  rw [hEq]
  have hTrace : H.trace = ∑ i, hH.isHermitian.eigenvalues i := hH.isHermitian.trace_eq_sum_eigenvalues
  have hProd := nonnegative_sum_product_lower Finset.univ
    (fun i => 2 * a * hH.isHermitian.eigenvalues i) (fun i _ => mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha) (hH.eigenvalues_nonneg i))
  have hPos : 0 < 1 + 2 * a * H.trace := by
    rw [hTrace]
    have ht : 0 ≤ ∑ i, hH.isHermitian.eigenvalues i := Finset.sum_nonneg (fun i _ => hH.eigenvalues_nonneg i)
    positivity
  apply inv_anti₀ (Real.sqrt_pos.mpr hPos)
  apply Real.sqrt_le_sqrt
  simpa only [Finset.sum_mul, Finset.mul_sum, hTrace] using hProd

end PeriodicBands

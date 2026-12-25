module

public import NHBandPoisson.CrossoverUnrestrictedShearComponents
public import NHBandPoisson.CrossoverCoupledShearEndpointMoments

/-! The covariance bound needed for a free shear factor in the
same row holds directly on the standardized coupling law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n + 1)
local notation "B" => (Fin n × I) ⊕ I
local notation "Z" => EuclideanSpace ℝ (B × Fin 2)

theorem integral_mul_crossoverUnrestrictedShearComponent
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hBulk : q ≤ 1 - δ) (hW : 0 < W)
    (b : I × Fin 2) (i j : J) :
    let S := ginibreFrameReindexedRowCovariance (k := k) (ginibreCyclicComplexRowCovariance n q W)
    let X (z : Z) (a : J) := Real.sqrt W * crossoverUnrestrictedShearComponents z b a
    (∫ z, X z i * X z j ∂gaussianProperComplex S) =
      (ginibreCyclicComplexRowCovariance n q 1 i j).re / 2 := by
  intro S X
  let K := ginibreCyclicComplexRowCovariance n q W
  let K₁ := ginibreCyclicComplexRowCovariance n q 1
  let C := gaussianProperComplexRealCovariance S
  let μ := multivariateGaussian (0 : Z) C
  let e (a : J) := ginibreFrameFullConditionedRowSiteIndex n k (a, b)
  let r := ginibreFrameGaussianRowIndex n k
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hS : S.PosSemidef := (hK.kronecker Matrix.PosDef.one).posSemidef.submatrix r
  have hC : C.PosSemidef := posSemidef_gaussianProperComplexRealCovariance hS
  have hCov := covariance_eval_multivariateGaussian (μ := (0 : Z)) hC (e i) (e j)
  rw [covariance_eq_sub (memLp_multivariateGaussian_coordinate C (e i))
    (memLp_multivariateGaussian_coordinate C (e j)), integral_multivariateGaussian_coordinate,
    zero_mul, sub_zero] at hCov
  change (∫ z : Z, (Real.sqrt W * z (e i)) * (Real.sqrt W * z (e j)) ∂μ) = _
  have hProduct (z : Z) : (Real.sqrt W * z (e i)) * (Real.sqrt W * z (e j)) =
      W * (z (e i) * z (e j)) := by rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt hW.le]
  simp only [hProduct, integral_const_mul]
  have hI : (∫ z : Z, z (e i) * z (e j) ∂μ) = C (e i) (e j) := hCov
  rw [hI]
  have hIdx (a : J) : r (e a).1 = (a, b.1) := by simp [r, e, ginibreFrameFullConditionedRowSiteIndex]
  have hPart (a : J) : (e a).2 = b.2 := rfl
  have hEntry : C (e i) (e j) = (1 / 2 : ℝ) * (K i j).re := by
    change ((1 / 2 : ℝ) • gaussianComplexMatrixRealification S) (e i) (e j) = _
    simp only [Matrix.smul_apply, gaussianComplexMatrixRealification, hPart, ite_true,
      ginibreFrameReindexedRowCovariance, Matrix.submatrix_apply, hIdx, Matrix.kronecker_apply,
      Matrix.one_apply_eq, mul_one, smul_eq_mul, r, S, K]
  have hWidth : K = ((W⁻¹ : ℝ) : ℂ) • K₁ := by
    change ((W⁻¹ : ℝ) : ℂ) • (ginibreCyclicComplexRowPrecision n q)⁻¹ =
      ((W⁻¹ : ℝ) : ℂ) • ((((1 : ℝ)⁻¹ : ℝ) : ℂ) • (ginibreCyclicComplexRowPrecision n q)⁻¹)
    simp
  rw [hEntry, hWidth, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  change W * (1 / 2 * (W⁻¹ * (K₁ i j).re)) = (K₁ i j).re / 2
  field_simp [hW.ne']

theorem memLp_standardized_crossoverUnrestrictedShearComponent
    (q W : ℝ) (b : I × Fin 2) (i : J) :
    let S := ginibreFrameReindexedRowCovariance (k := k) (ginibreCyclicComplexRowCovariance n q W)
    MemLp (fun z : Z ↦ Real.sqrt W * crossoverUnrestrictedShearComponents z b i) 2
      (gaussianProperComplex S) := by
  intro S
  exact (memLp_multivariateGaussian_coordinate (gaussianProperComplexRealCovariance S)
    (ginibreFrameFullConditionedRowSiteIndex n k (i, b))).const_mul _

theorem sum_abs_integral_mul_crossoverUnrestrictedShearComponent_le
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hn : 1 ≤ n) (hW : 0 < W) (b : I × Fin 2) (e : Equiv.Perm J) (i : J) :
    let S := ginibreFrameReindexedRowCovariance (k := k) (ginibreCyclicComplexRowCovariance n q W)
    let X (j : J) (z : Z) := Real.sqrt W * crossoverUnrestrictedShearComponents z b (e j)
    (∑ j, |∫ z, X i z * X j z ∂gaussianProperComplex S|) ≤ (12 / δ ^ 2) ^ 2 / 2 := by
  intro S X
  let μ := gaussianProperComplex S
  change (∑ j, |∫ z, X i z * X j z ∂μ|) ≤ _
  have h (j : J) : (∫ z, X i z * X j z ∂μ) =
      (ginibreCyclicComplexRowCovariance n q 1 (e i) (e j)).re / 2 :=
    integral_mul_crossoverUnrestrictedShearComponent hq hδ hBulk hW b (e i) (e j)
  simp_rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ j, ‖ginibreCyclicComplexRowCovariance n q 1 (e i) (e j)‖ :=
      Finset.sum_le_sum fun j _ ↦ Complex.abs_re_le_norm _
    _ = ∑ j, ‖ginibreCyclicComplexRowCovariance n q 1 (e i) j‖ :=
      Equiv.sum_comp e (fun j : J ↦ ‖ginibreCyclicComplexRowCovariance n q 1 (e i) j‖)
    _ ≤ _ := sum_norm_ginibreCyclicComplexRowCovariance_one_le hq hδ hδ' hBulk hn (e i)


theorem integral_sq_crossoverFreeShearLinearForm_le
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hn : 1 ≤ n) (hW : 0 < W) (b : I × Fin 2) (e : Equiv.Perm J) (u : J → ℝ) :
    let S := ginibreFrameReindexedRowCovariance (k := k) (ginibreCyclicComplexRowCovariance n q W)
    let F (z : Z) := ∑ i, u i * (Real.sqrt W * crossoverUnrestrictedShearComponents z b (e i))
    MemLp F 2 (gaussianProperComplex S) ∧
      (∫ z, (F z) ^ 2 ∂gaussianProperComplex S) ≤ ((12 / δ ^ 2) ^ 2 / 2) * ∑ i, (u i) ^ 2 := by
  intro S F
  let μ := gaussianProperComplex S
  let X (i : J) (z : Z) := Real.sqrt W * crossoverUnrestrictedShearComponents z b (e i)
  have hX (i : J) : MemLp (X i) 2 μ :=
    memLp_standardized_crossoverUnrestrictedShearComponent q W b (e i)
  refine ⟨memLp_finsetSum _ (fun i _ ↦ (hX i).const_mul _), ?_⟩
  apply integral_sq_crossoverRegressionLinear_le μ X hX u
  exact sum_abs_integral_mul_crossoverUnrestrictedShearComponent_le hq hδ hδ' hBulk hn hW b e

end NHBandPoisson

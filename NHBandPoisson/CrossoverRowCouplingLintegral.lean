module

public import NHBandPoisson.CrossoverConditionedShearCoupling
public import NHBandPoisson.CrossoverConditionedDiagonalCoupling

/-! Express the squared diagonal and shear coupling costs as
nonnegative integrals, so the estimates can be iterated by Tonelli. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

theorem lintegral_ofReal_crossoverCoupledFreeDiagonal_sq
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hW : 0 < W) (n : ℕ) :
    (∫⁻ z : EuclideanSpace ℝ (Fin (n + 1)), ENNReal.ofReal
      (W * ∑ i : Fin (n + 1), (z i - crossoverScalarFullIncrements (crossoverCoupledFreeDiagonal z) i) ^ 2)
      ∂quadraticRingReferenceGaussian q W (n + 1)) =
      ENNReal.ofReal (3 / (2 * (1 - q))) := by
  let μ := quadraticRingReferenceGaussian q W (n + 1)
  let _ : IsGaussian μ := by unfold μ quadraticRingReferenceGaussian; infer_instance
  let D (z : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :=
    (z i - crossoverScalarFullIncrements (crossoverCoupledFreeDiagonal z) i) ^ 2
  have hI (i : Fin (n + 1)) : Integrable (fun z ↦ D z i) μ := by
    let g := ((n + 1 : ℝ)⁻¹) • quadraticOpenEndpointSum n
    have hLp : MemLp (fun z ↦ g z) 2 μ := g.comp_memLp' IsGaussian.memLp_two_id
    convert hLp.integrable_sq using 1
    funext z
    unfold D
    rw [crossoverCoupledFreeDiagonal_sub]
    change (quadraticOpenEndpointSum n z / (n + 1 : ℝ)) ^ 2 =
      ((n + 1 : ℝ)⁻¹ * quadraticOpenEndpointSum n z) ^ 2
    rw [div_eq_inv_mul]
  change (∫⁻ z, ENNReal.ofReal (W * ∑ i, D z i) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_finsetSum _ fun i _ ↦ hI i).const_mul W)
    (ae_of_all μ (fun z ↦ mul_nonneg hW.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))),
    integral_const_mul, integral_finsetSum _ (fun i _ ↦ hI i)]
  exact congrArg ENNReal.ofReal
    (width_mul_sum_integral_sq_crossoverCoupledFreeDiagonal hq hδ hδ' hBulk hW n)

theorem lintegral_ofReal_ginibreFrameFullConditionedRow_coupling_sq_le
    {n k : ℕ} {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hBulk : q ≤ 1 - δ) (hW : 0 < W)
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let S := ginibreFrameReindexedRowCovariance (k := k) K
    let A := ginibreFrameClosingGaussianConstraint a x
    let P := gaussianConstraintResidual S A
    let R := gaussianMatrixReadout (gaussianComplexMatrixRealification P)
    (∫⁻ z, ENNReal.ofReal (W * ∑ i, (z i - R z i) ^ 2) ∂gaussianProperComplex S) ≤
      ENNReal.ofReal ((3 / min (2 / 3 : ℝ) (2 * δ)) * k) := by
  intro K S A P R
  let I := ((Fin n × Fin k) ⊕ Fin k) × Fin 2
  let μ := gaussianProperComplex S
  let _ : IsGaussian μ := by unfold μ gaussianProperComplex; infer_instance
  let D (z : EuclideanSpace ℝ I) (i : I) := (z i - R z i) ^ 2
  have hI (i : I) : Integrable (fun z ↦ D z i) μ := by
    let e : EuclideanSpace ℝ I →L[ℝ] ℝ := PiLp.proj 2 (fun _ : I ↦ ℝ) i
    let g := e - e.comp R
    have hLp : MemLp (fun z ↦ g z) 2 μ := g.comp_memLp' IsGaussian.memLp_two_id
    exact hLp.integrable_sq
  change (∫⁻ z, ENNReal.ofReal (W * ∑ i, D z i) ∂μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_finsetSum _ fun i _ ↦ hI i).const_mul W)
    (ae_of_all μ (fun z ↦ mul_nonneg hW.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))),
    integral_const_mul, integral_finsetSum _ (fun i _ ↦ hI i)]
  exact ENNReal.ofReal_le_ofReal (ginibreFrameFullConditionedRow_gaussian_coupling hq hδ hBulk hW a x).2

end NHBandPoisson

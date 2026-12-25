module

public import NHBandPoisson.CrossoverCoupledShearRegression
public import NHBandPoisson.GinibreBandedInverse

/-! The fixed-dimensional endpoint in the actual shear regression
has a uniformly bounded second moment on any bounded-weight tube. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n + 1)
local notation "B" => (Fin n × I) ⊕ I
local notation "Z" => EuclideanSpace ℝ (B × Fin 2)
local notation "M" => Matrix I I ℂ
local notation "X" => Fin n → HermitianMatrixCoordinates k

theorem memLp_crossoverCoupledShearEndpoint
    (K : Matrix J J ℂ) (a : Fin n → ℝ) (x : X) (s : ℝ) (b : I × Fin 2) :
    MemLp (fun z : Z ↦ crossoverCoupledShearEndpoint a x s z b) 2
      (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)) := by
  let A := ginibreFrameClosingGaussianConstraint a x
  let T := gaussianMatrixReadout (gaussianComplexMatrixRealification A)
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : I × Fin 2 ↦ ℝ) b
  unfold gaussianProperComplex
  exact ((IsGaussian.memLp_two_id.continuousLinearMap_comp (P.comp T)).const_mul _)

theorem sum_integral_sq_crossoverCoupledShearEndpoint
    (K : Matrix J J ℂ) (hK : K.PosDef) (a : Fin n → ℝ) (x : X) (s : ℝ) :
    let S := ginibreFrameReindexedRowCovariance (k := k) K
    let A := ginibreFrameClosingGaussianConstraint a x
    (∑ b : I × Fin 2, ∫ z : Z, (crossoverCoupledShearEndpoint a x s z b) ^ 2 ∂gaussianProperComplex S) =
      (s / Real.sqrt (n + 1 : ℝ)) ^ 2 * (gaussianConstraintCovariance S A).trace.re := by
  intro S A
  let T := gaussianMatrixReadout (gaussianComplexMatrixRealification A)
  have hS : S.PosSemidef := ((hK.kronecker Matrix.PosDef.one).submatrix
    (ginibreFrameGaussianRowIndex n k).injective).posSemidef
  have hQ : (A * S * Aᴴ).PosSemidef := hS.mul_mul_conjTranspose_same A
  have hMap : (gaussianProperComplex S).map T = gaussianProperComplex (A * S * Aᴴ) :=
    gaussianProperComplex_map_matrix hS A
  have hPush (i : I × Fin 2) : (∫ z : Z, (T z i) ^ 2 ∂gaussianProperComplex S) =
      ∫ z : EuclideanSpace ℝ (I × Fin 2), (z i) ^ 2 ∂gaussianProperComplex (A * S * Aᴴ) := by
    rw [← hMap]
    have hi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : I × Fin 2 ↦ ℝ) i).continuous
    exact (integral_map_of_stronglyMeasurable T.continuous.measurable (hi.pow 2).stronglyMeasurable).symm
  change (∑ b : I × Fin 2, ∫ z : Z, ((s / Real.sqrt (n + 1 : ℝ)) * T z b) ^ 2
    ∂gaussianProperComplex S) = _
  simp_rw [mul_pow, integral_const_mul, hPush]
  rw [← Finset.mul_sum, integral_sq_gaussianProperComplex_coordinates hQ]
  rfl

theorem norm_ginibreRowConstraintCovariance_le_of_row_sums
    {K : Matrix J J ℂ} (E : J → M) {R H : ℝ}
    (hK : ∀ i, (∑ j, ‖K i j‖) ≤ R) (hH : 0 ≤ H) (hE : ∀ i, ‖E i‖ ≤ H) :
    ‖gaussianConstraintCovariance (K ⊗ₖ (1 : M)) (ginibreRowConstraintMatrix E)‖ ≤
      (n + 1 : ℝ) * R * H ^ 2 := by
  rw [ginibreRowConstraintCovariance_eq_sum]
  calc
    _ ≤ ∑ i : J, ∑ j : J, ‖K i j • ((E i)ᴴ * E j)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i : J, ∑ j : J, ‖K i j‖ * H ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, sq]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul (hE i) (hE j) (norm_nonneg (E j)) hH
    _ ≤ ∑ _ : J, R * H ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hK i) (sq_nonneg _)
    _ = _ := by simp [mul_assoc]

set_option maxHeartbeats 5300000 in
theorem sum_integral_sq_crossoverCoupledShearEndpoint_cyclic_le
    {q δ W H : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hn : 1 ≤ n) (hW : 0 < W) (a : Fin n → ℝ) (x : X)
    (hH : 0 ≤ H) (hE : ∀ i, ‖ginibreFrameClosingRowWeight a x i‖ ≤ H) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let S := ginibreFrameReindexedRowCovariance (k := k) K
    (∑ b : I × Fin 2, ∫ z : Z, (crossoverCoupledShearEndpoint a x (Real.sqrt W) z b) ^ 2
      ∂gaussianProperComplex S) ≤ (k : ℝ) * (12 / δ ^ 2) ^ 2 * H ^ 2 := by
  intro K S
  let E := ginibreFrameClosingRowWeight a x
  let K₁ := ginibreCyclicComplexRowCovariance n q 1
  let C₁ := gaussianConstraintCovariance (K₁ ⊗ₖ (1 : M)) (ginibreRowConstraintMatrix E)
  let L : ℝ := n + 1
  let R : ℝ := (12 / δ ^ 2) ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hWidth : K = ((W⁻¹ : ℝ) : ℂ) • K₁ := by
    change ((W⁻¹ : ℝ) : ℂ) • (ginibreCyclicComplexRowPrecision n q)⁻¹ =
      ((W⁻¹ : ℝ) : ℂ) • ((((1 : ℝ)⁻¹ : ℝ) : ℂ) • (ginibreCyclicComplexRowPrecision n q)⁻¹)
    simp
  have hCov : gaussianConstraintCovariance S (ginibreFrameClosingGaussianConstraint a x) =
      ((W⁻¹ : ℝ) : ℂ) • C₁ := by
    rw [show S = ginibreFrameReindexedRowCovariance (k := k) K from rfl,
      gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance, hWidth, Matrix.smul_kronecker]
    unfold C₁ gaussianConstraintCovariance
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hNorm : ‖C₁‖ ≤ L * R * H ^ 2 :=
    norm_ginibreRowConstraintCovariance_le_of_row_sums E
      (sum_norm_ginibreCyclicComplexRowCovariance_one_le hq hδ hδ' hBulk hn) hH hE
  have hTrace : C₁.trace.re ≤ (k : ℝ) * (L * R * H ^ 2) := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    calc
      _ ≤ ∑ _ : I, L * R * H ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
          ((norm_entry_le_ginibreL2OperatorNorm C₁ i i).trans hNorm)
      _ = _ := by simp
  rw [sum_integral_sq_crossoverCoupledShearEndpoint K hK a x, hCov, Matrix.trace_smul]
  change (Real.sqrt W / Real.sqrt L) ^ 2 * ((((W⁻¹ : ℝ) : ℂ) * C₁.trace).re) ≤ (k : ℝ) * R * H ^ 2
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_pow,
    Real.sq_sqrt hW.le, Real.sq_sqrt hL.le]
  have hScale : W / L * (W⁻¹ * C₁.trace.re) = L⁻¹ * C₁.trace.re := by field_simp [hW.ne', hL.ne']
  rw [hScale, ← div_eq_inv_mul, div_le_iff₀ hL]
  convert hTrace using 1
  ring

end NHBandPoisson

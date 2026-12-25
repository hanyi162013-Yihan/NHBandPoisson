module

public import NHBandPoisson.CrossoverConditionedShearCoupling
public import NHBandPoisson.CrossoverCyclicShearRegressionBound

/-! On the actual terminal-regression coupling, each standardized
site correction factors through a single fixed-dimensional endpoint. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n + 1)
local notation "B" => (Fin n × I) ⊕ I
local notation "Z" => EuclideanSpace ℝ (B × Fin 2)
local notation "M" => Matrix I I ℂ
local notation "X" => Fin n → HermitianMatrixCoordinates k

theorem gaussianConstraintRegression_ginibreFrameReindexedRowCovariance
    (K : Matrix J J ℂ) (a : Fin n → ℝ) (x : X) :
    let e := ginibreFrameGaussianRowIndex n k
    let E := ginibreFrameClosingRowWeight a x
    gaussianConstraintRegression (ginibreFrameReindexedRowCovariance K)
      (ginibreFrameClosingGaussianConstraint a x) =
      (gaussianConstraintRegression (K ⊗ₖ (1 : M)) (ginibreRowConstraintMatrix E)).submatrix e id := by
  intro e E
  let S := K ⊗ₖ (1 : M)
  let A := ginibreRowConstraintMatrix E
  let C := (gaussianConstraintCovariance S A)⁻¹
  unfold gaussianConstraintRegression
  rw [gaussianConstraintCovariance_ginibreFrameReindexedRowCovariance]
  change S.submatrix e e * (A.submatrix id e)ᴴ * C = (S * Aᴴ * C).submatrix e id
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  exact Matrix.submatrix_mul_equiv (S * Aᴴ) C e (Equiv.refl _) id

theorem crossoverShearSiteRegression_cyclic_eq_at_one
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hBulk : q ≤ 1 - δ) (hW : 0 < W)
    (a : Fin n → ℝ) (x : X) (i : J) :
    let E := ginibreFrameClosingRowWeight a x
    crossoverShearSiteRegression (ginibreCyclicComplexRowCovariance n q W) E i =
      crossoverShearSiteRegression (ginibreCyclicComplexRowCovariance n q 1) E i := by
  intro E
  let K := ginibreCyclicComplexRowCovariance n q 1
  let S := K ⊗ₖ (1 : M)
  let A := ginibreRowConstraintMatrix E
  let C := gaussianConstraintCovariance S A
  let c : ℂ := (W⁻¹ : ℝ)
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk (by norm_num : (0 : ℝ) < 1) n).1
  have hC : IsUnit C.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (ginibreFrameFrozenRow_regression K hK a x).1.isUnit
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hW.ne')
  let _ := invertibleOfNonzero hc
  have hWidth : ginibreCyclicComplexRowCovariance n q W = c • K := by
    change c • (ginibreCyclicComplexRowPrecision n q)⁻¹ =
      c • (((1 : ℝ)⁻¹ : ℝ) : ℂ) • (ginibreCyclicComplexRowPrecision n q)⁻¹
    simp
  have hCov : gaussianConstraintCovariance (c • S) A = c • C := by
    change A * (c • S) * Aᴴ = c • (A * S * Aᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hInv : (c • C)⁻¹ = ⅟c • C⁻¹ := Matrix.inv_smul (A := C) c hC
  have hRegression : gaussianConstraintRegression (c • S) A = gaussianConstraintRegression S A := by
    unfold gaussianConstraintRegression
    change (c • S) * Aᴴ * (gaussianConstraintCovariance (c • S) A)⁻¹ = S * Aᴴ * C⁻¹
    rw [hCov, hInv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_invOf_self, one_smul]
  rw [hWidth]
  unfold crossoverShearSiteRegression
  rw [Matrix.smul_kronecker, hRegression]

def crossoverCoupledShearEndpoint (a : Fin n → ℝ) (x : X) (s : ℝ) (z : Z) :
    I × Fin 2 → ℝ :=
  (s / Real.sqrt (n + 1 : ℝ)) •
    (gaussianComplexMatrixRealification (ginibreFrameClosingGaussianConstraint a x) *ᵥ z.ofLp)

theorem crossoverCoupledShear_site_sub_eq_regression
    (K : Matrix J J ℂ) (hK : K.PosDef)
    (a : Fin n → ℝ) (x : X) (s : ℝ) (z : Z) (i : J) (b : I × Fin 2) :
    let w := ginibreFrameCoupledFreeRow K ((a, x), z)
    let e := ginibreFrameFullConditionedRowSiteIndex n k
    let E := ginibreFrameClosingRowWeight a x
    s * (z (e (i, b)) - ginibreFrameFullConditionedRowSiteReadout a x w (i, b)) =
      (gaussianComplexMatrixRealification
        ((Real.sqrt (n + 1 : ℝ) : ℂ) • crossoverShearSiteRegression K E i) *ᵥ
        crossoverCoupledShearEndpoint a x s z) b := by
  intro w e E
  let A := ginibreFrameClosingGaussianConstraint a x
  let S := ginibreFrameReindexedRowCovariance (k := k) K
  let R := gaussianConstraintRegression S A
  let Rt := gaussianConstraintRegression (K ⊗ₖ (1 : M)) (ginibreRowConstraintMatrix E)
  let g := ginibreFrameGaussianRowIndex n k
  have hR : R = Rt.submatrix g id := gaussianConstraintRegression_ginibreFrameReindexedRowCovariance K a x
  have hRead : ginibreFrameFullConditionedRowSiteReadout a x w (i, b) =
      (gaussianComplexMatrixRealification (1 - R * A) *ᵥ z.ofLp) (e (i, b)) := by
    exact congrArg (fun u : Z ↦ u (e (i, b)))
      (ginibreFrameFullConditionedRowReadout_coupledFreeRow K hK a x z)
  rw [hRead, gaussianComplexMatrixRealification_sub, gaussianComplexMatrixRealification_one,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_sub_cancel,
    gaussianComplexMatrixRealification_mul, ← Matrix.mulVec_mulVec]
  let v := gaussianComplexMatrixRealification A *ᵥ z.ofLp
  have hSite : (gaussianComplexMatrixRealification R *ᵥ v) (e (i, b)) =
      (gaussianComplexMatrixRealification (crossoverShearSiteRegression K E i) *ᵥ v) b := by
    rw [hR]
    have hRow (j : I × Fin 2) :
        gaussianComplexMatrixRealification (Rt.submatrix g id) (e (i, b)) j =
          gaussianComplexMatrixRealification (crossoverShearSiteRegression K E i) b j := by
      change gaussianComplexMatrixRealification (Rt.submatrix g id) (g.symm (i, b.1), b.2) j = _
      unfold gaussianComplexMatrixRealification crossoverShearSiteRegression
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq, Rt]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun c : ℝ ↦ c * v j) (hRow j)
  change s * (gaussianComplexMatrixRealification R *ᵥ v) (e (i, b)) = _
  rw [hSite, gaussianComplexMatrixRealification_real_smul]
  unfold crossoverCoupledShearEndpoint
  change s * (gaussianComplexMatrixRealification (crossoverShearSiteRegression K E i) *ᵥ v) b =
    ((Real.sqrt (n + 1 : ℝ) • gaussianComplexMatrixRealification
      (crossoverShearSiteRegression K E i)) *ᵥ ((s / Real.sqrt (n + 1 : ℝ)) • v)) b
  have hs : Real.sqrt (n + 1 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, div_mul_cancel₀ _ hs]
  rfl

end NHBandPoisson

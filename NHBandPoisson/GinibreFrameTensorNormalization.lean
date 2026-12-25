module

public import NHBandPoisson.GinibreFrameMassJacobian
public import NHBandPoisson.GinibreFlatAugmentedFlavorNorm

/-! The physical spatial normalization and Jacobian in the spatial-flavor coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker BigOperators

namespace NHBandPoisson

variable {k n : ℕ}
local notation "F" => Fin k
local notation "I" => Fin (n+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "U" => (GinibreHermitianComponent k → RingIncrements (n+1))

def ginibreFrameTensorPhysicalPrefix (x : U) (i : I) : Matrix P P ℂ :=
  ginibreFramePhysicalPrefix x i ⊗ₖ (1:M)

theorem ginibreFrameTensorPhysicalPrefix_isUnit (x : U) (i : I) :
    IsUnit (ginibreFrameTensorPhysicalPrefix x i).det := by
  have hH (j : I) : IsUnit (ginibreFrameAnchoredPrefix x j) := (ginibreFrameActualTangentPrefix x j).isUnit
  have hS := ginibreFrameMassRoot_posDef n (ginibreFrameAnchoredPrefix x) hH
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (hS.inv.isUnit.mul (hH i))
  change IsUnit (ginibreFramePhysicalPrefix x i ⊗ₖ (1:M)).det
  exact (ginibreKronecker_one_det_inv _ h).1

private theorem ginibreSum_kronecker_one (A : I → M) :
    (∑ i, A i ⊗ₖ (1:M))=(∑ i, A i) ⊗ₖ (1:M) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]

theorem ginibreFrameTensorPhysicalPrefix_mass (x : U) :
    (∑ i, ginibreFrameTensorPhysicalPrefix x i*(ginibreFrameTensorPhysicalPrefix x i)ᴴ)=
      ((n+1:ℕ):ℝ) • (1 : Matrix P P ℂ) := by
  have h := ginibreFramePhysicalPrefix_mean_mass x
  change (((n+1:ℕ):ℝ)⁻¹:ℝ) • (∑ i, ginibreFramePhysicalPrefix x i*(ginibreFramePhysicalPrefix x i)ᴴ)=1 at h
  have hn : ((n+1:ℕ):ℝ)≠0 := by positivity
  have h' := congrArg (fun A : M ↦ ((n+1:ℕ):ℝ) • A) h
  change ((n+1:ℕ):ℝ) • (_ • (∑ i, ginibreFramePhysicalPrefix x i*(ginibreFramePhysicalPrefix x i)ᴴ))=_ at h'
  rw [smul_smul,mul_inv_cancel₀ hn,one_smul] at h'
  simp_rw [ginibreFrameTensorPhysicalPrefix,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,ginibreSum_kronecker_one,h',Matrix.smul_kronecker,
    Matrix.one_kronecker_one]

theorem ginibreFrameTensorPhysicalPrefix_inverseMean_det (x : U) :
    (ginibreCycleInverseMassMean n (ginibreFrameTensorPhysicalPrefix x)).det=(ginibreFramePhysicalJacobian x)^k := by
  have hMean : ginibreCycleInverseMassMean n (ginibreFrameTensorPhysicalPrefix x)=
      ginibreCycleInverseMassMean n (ginibreFramePhysicalPrefix x) ⊗ₖ (1:M) := by
    unfold ginibreCycleInverseMassMean
    simp_rw [ginibreFrameTensorPhysicalPrefix,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.inv_kronecker,inv_one,ginibreSum_kronecker_one,
      Matrix.smul_kronecker]
  rw [hMean,Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one,Fintype.card_fin]
  rfl

theorem norm_ginibreFrameTensorPhysicalPrefix_sub_one_le (hk : 0<k) (x : U)
    (hTube : (k:ℝ)*ginibreFrameActualPrefixDeviation x≤1/6) (i : I) :
    ‖ginibreFrameTensorPhysicalPrefix x i-1‖≤8*(k*ginibreFrameActualPrefixDeviation x) := by
  have he : ginibreFrameTensorPhysicalPrefix x i-1=(ginibreFramePhysicalPrefix x i-1) ⊗ₖ (1:M) := by
    unfold ginibreFrameTensorPhysicalPrefix
    rw [← Matrix.one_kronecker_one]
    ext j v
    simp only [Matrix.sub_apply,Matrix.kroneckerMap_apply,sub_mul]
  rw [he]
  exact (l2_norm_ginibreKronecker_one_le _).trans (norm_ginibreFramePhysicalPrefix_sub_one_le hk x hTube i)

end NHBandPoisson

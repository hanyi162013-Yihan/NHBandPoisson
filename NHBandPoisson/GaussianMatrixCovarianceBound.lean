module

public import NHBandPoisson.RectangularGaussianMatrixLaw

/-! An operator norm bound for a Gaussian innovation bounds its covariance. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Matrix

namespace NHBandPoisson

theorem posSemidef_smul_one_sub_gram {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) {r : ℝ} (_hr : 0≤r) (hA : ‖rectangularEuclideanLinear A‖≤r) :
    ((r^2) • (1:Matrix I I ℝ)-A*Aᴴ).PosSemidef := by
  have h₁ : ((r^2) • (1:Matrix I I ℝ)).IsHermitian :=
    ((Matrix.PosSemidef.one (n:=I) (R:=ℝ)).smul (sq_nonneg r)).isHermitian
  have h₂ := (posSemidef_self_mul_conjTranspose A).isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (h₁.sub h₂) fun x ↦ ?_
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 x
  let B := rectangularEuclideanLinear Aᴴ
  have hB : ‖B‖≤r := by
    unfold B
    rwa [← rectangularEuclideanLinear_adjoint,LinearIsometryEquiv.norm_map]
  have h := (B.le_opNorm y).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hSq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hSq
  have hEq : x ⬝ᵥ ((A*Aᴴ) *ᵥ x)=∑ j, (B y j)^2 := by
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
    have hTr : x ᵥ* A = Aᴴ *ᵥ x := by
      rw [← Matrix.mulVec_transpose]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hTr]
    simp only [B,y,rectangularEuclideanLinear_apply,dotProduct,pow_two]
  rw [star_trivial,Matrix.sub_mulVec,dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul,hEq,smul_eq_mul,sub_nonneg]
  convert hSq using 1
  simp only [dotProduct,pow_two,y]

end NHBandPoisson

module

public import NHBandPoisson.GinibreResidualGradeCompression
public import NHBandPoisson.GinibreScalarComplementInvariance

/-! At real values of the grade parameter the adjoint blocks are a scalar
compression of one full source operator, so the endpoint determinants
agree in every orthonormal complement basis. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
local notation "M" => Matrix I I ℂ

theorem ginibreSpecialGradeSite_real_eq_siteCompressed
    (B Θ K D M₀ : M) (a : ℂ) (ω : ℝ) (Q : Matrix I P ℂ) :
    ginibreSpecialGradeSite B Θ K D M₀ a (ω:ℂ) Q =
      ginibreSpecialSiteCompressed B (a • (Θ*D)+(ω:ℂ) • M₀) (Dᴴ*K*D) 1 1 Q := by
  have hω : star (ω:ℂ)=(ω:ℂ) := by simp [Complex.star_def]
  unfold ginibreSpecialGradeSite ginibreSpecialSiteCompressed
  simp only [Matrix.mul_one,Matrix.conjTranspose_one,Matrix.one_mul,one_smul,star_one,neg_one_smul,
    Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hω,Matrix.mul_add,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_smul,neg_add_rev,neg_smul,sub_eq_add_neg,add_comm]

end NHBandPoisson

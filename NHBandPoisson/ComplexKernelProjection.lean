module

public import NHBandPoisson.ComplexKernelGaussian
public import NHBandPoisson.JointConstraintGram

/-! The projected Gaussian depends only on the constrained subspace.
Changing its free-coordinate basis does not change the projection. -/

@[expose] public section

open scoped Matrix BigOperators ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem kernelCoordinateProjection_mem (B : Matrix I J ℂ) (x : I → ℂ) :
    ∃ y : J → ℂ, B*ᵥy=kernelCoordinateProjection B*ᵥx := by
  refine ⟨(Bᴴ*B)⁻¹*ᵥ(Bᴴ*ᵥx),?_⟩
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  rfl

theorem star_mulVec_projection_residual (B : Matrix I J ℂ) (hB : (Bᴴ*B).det≠0) (x : I → ℂ) :
    Bᴴ*ᵥ(x-kernelCoordinateProjection B*ᵥx)=0 := by
  unfold kernelCoordinateProjection
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← Matrix.mul_assoc Bᴴ,← Matrix.mul_assoc Bᴴ B,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),Matrix.one_mul,sub_self]

theorem kernelCoordinateProjection_mulVec_eq_of_constraints
    (B : Matrix I J ℂ) (hB : (Bᴴ*B).det≠0) (x y : I → ℂ)
    (hy : ∃ z : J → ℂ, B*ᵥz=y) (hOrth : Bᴴ*ᵥ(x-y)=0) :
    kernelCoordinateProjection B*ᵥx=y := by
  obtain ⟨z,rfl⟩ := hy
  rw [Matrix.mulVec_sub,sub_eq_zero,Matrix.mulVec_mulVec] at hOrth
  unfold kernelCoordinateProjection
  rw [← Matrix.mulVec_mulVec, hOrth,Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),Matrix.mul_one]

theorem kernelCoordinateProjection_eq_of_same_range
    (B : Matrix I J ℂ) (C : Matrix I K ℂ) (hB : (Bᴴ*B).det≠0) (hC : (Cᴴ*C).det≠0)
    (h : ∀ y : I → ℂ, (∃ z : J → ℂ, B*ᵥz=y) ↔ ∃ z : K → ℂ,C*ᵥz=y) :
    kernelCoordinateProjection B=kernelCoordinateProjection C := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  apply kernelCoordinateProjection_mulVec_eq_of_constraints B hB x
  · exact (h _).mpr (kernelCoordinateProjection_mem C x)
  · have hC' := star_mulVec_projection_residual C hC x
    have hCol (j : J) : ∃ z : K → ℂ, C*ᵥz=B.col j := (h _).mp
      ⟨Pi.single j 1,by rw [Matrix.mulVec_single_one]⟩
    choose z hz using hCol
    let A : Matrix K J ℂ := Matrix.of fun i j ↦ z j i
    have hA : C*A=B := by
      ext i j
      exact congrFun (hz j) i
    rw [← hA,Matrix.conjTranspose_mul,← Matrix.mulVec_mulVec,hC',Matrix.mulVec_zero]

theorem kernelCoordinateProjection_unitary (B : Matrix I J ℂ) (U : Matrix I I ℂ)
    (hU : Uᴴ*U=1) :
    kernelCoordinateProjection (U*B)=U*kernelCoordinateProjection B*Uᴴ := by
  unfold kernelCoordinateProjection
  rw [Matrix.conjTranspose_mul]
  have he : (Bᴴ*Uᴴ)*(U*B)=Bᴴ*B := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul]
  rw [he]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem det_constraintKernelGraph_gram_ne_zero (B : Matrix I J ℂ) :
    ((constraintKernelGraph B)ᴴ*constraintKernelGraph B).det≠0 := by
  have hI : Function.Injective (constraintKernelGraph B).mulVec := by
    intro u v h
    funext j
    have hj := congrFun h (Sum.inr j)
    change ((1:Matrix J J ℂ)*ᵥu) j=((1:Matrix J J ℂ)*ᵥv) j at hj
    simpa only [Matrix.one_mulVec] using hj
  have hPD := Matrix.PosDef.conjTranspose_mul_self (constraintKernelGraph B) hI
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit)

end NHBandPoisson

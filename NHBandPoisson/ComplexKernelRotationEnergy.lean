module

public import NHBandPoisson.ComplexKernelProjection

/-! Rotate a constrained Gaussian together with its deterministic
shift. Both the normal energy and the projected Gaussian law agree. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate NNReal ENNReal

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem kernelCoordinateProjection_rotation_intertwines (B : Matrix I J ℂ) (U : Matrix I I ℂ)
    (hU : Uᴴ*U=1) :
    kernelCoordinateProjection (U*B)*U=U*kernelCoordinateProjection B := by
  rw [kernelCoordinateProjection_unitary B U hU,Matrix.mul_assoc,hU,Matrix.mul_one]

theorem directionLengthSq_kernelNormal_unitary (B : Matrix I J ℂ) (U : Matrix I I ℂ)
    (hU : Uᴴ*U=1) (s : I → ℂ) :
    directionLengthSq (U*ᵥs-kernelCoordinateProjection (U*B)*ᵥ(U*ᵥs))=
      directionLengthSq (s-kernelCoordinateProjection B*ᵥs) := by
  rw [Matrix.mulVec_mulVec,kernelCoordinateProjection_rotation_intertwines B U hU,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_sub,directionLengthSq_mulVec_of_star_mul_eq_one U hU]

theorem lintegral_kernelCoordinateProjection_rotate (σ : ℝ≥0) (B : Matrix I J ℂ) (U : Matrix I I ℂ)
    (hU : Uᴴ*U=1) (s : I → ℂ) {F : (I → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x,F (U*ᵥ(kernelCoordinateProjection B*ᵥ(x-s))) ∂Measure.pi (fun _ : I ↦ circularGaussian σ))=
      ∫⁻ x,F (kernelCoordinateProjection (U*B)*ᵥ(x-U*ᵥs)) ∂Measure.pi (fun _ : I ↦ circularGaussian σ) := by
  let μ := Measure.pi (fun _ : I ↦ circularGaussian σ)
  let G (x : I → ℂ) := F (kernelCoordinateProjection (U*B)*ᵥ(x-U*ᵥs))
  have hm : Measurable G := hF.comp (continuous_const.matrix_mulVec
    (continuous_id.sub continuous_const)).measurable
  have hmp : MeasurePreserving (fun x ↦ U*ᵥx) μ μ :=
    ⟨(continuous_const.matrix_mulVec continuous_id).measurable,
      map_circularGaussian_pi_mulVec σ U (mul_eq_one_comm.mp hU)⟩
  refine (lintegral_congr fun x ↦ ?_).trans (hmp.lintegral_comp hm)
  have h := congrArg (fun A : Matrix I I ℂ ↦ A*ᵥ(x-s))
    (kernelCoordinateProjection_rotation_intertwines B U hU)
  simp only [← Matrix.mulVec_mulVec] at h
  rw [← Matrix.mulVec_sub]
  exact congrArg F h.symm

end NHBandPoisson

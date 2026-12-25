module

public import NHBandPoisson.SchurFlagVolumeFactor
public import NHBandPoisson.ComplexKernelGaussian
public import NHBandPoisson.OrderedSchurBasis

/-! One column integral in the Gaussian construction of flag measure. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise BigOperators NNReal ENNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

theorem lintegral_standardGaussianCoordinateMoment (j : I) (a : ℕ) :
    (∫⁻ x : I → ℂ, ENNReal.ofReal ((‖x j‖ ^ 2) ^ a) * ENNReal.ofReal (Real.exp (-directionLengthSq x))) =
      ENNReal.ofReal (Real.pi ^ Fintype.card I) * (a.factorial : ℝ≥0∞) := by
  let M (x : I → ℂ) := ENNReal.ofReal ((‖x j‖ ^ 2) ^ a)
  have hM : Measurable M := ENNReal.measurable_ofReal.comp
    ((((measurable_pi_apply j).norm).pow_const 2).pow_const _)
  have hm : (∫⁻ x : I → ℂ, M x ∂Measure.pi (fun _ : I ↦ circularGaussian (1/2))) =
      (a.factorial : ℝ≥0∞) := by
    rw [← unitCircularGaussian_norm_sq_moment a]
    exact (measurePreserving_eval (μ := fun _ : I ↦ circularGaussian (1/2)) j).lintegral_comp
      (ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const 2).pow_const _))
  have he := lintegral_gaussianPi_eq_energy (σ := 1/2) (by norm_num) hM
  rw [hm] at he
  have hnorm : 2 * ((1/2 : ℝ≥0) : ℝ) = 1 := by norm_num
  have hπ : 2 * Real.pi * ((1/2 : ℝ≥0) : ℝ) = Real.pi := by
    calc
      _ = Real.pi * (2 * ((1/2 : ℝ≥0) : ℝ)) := by ring
      _ = Real.pi := by rw [hnorm,mul_one]
  rw [hπ,hnorm,inv_pow] at he
  simp only [div_one] at he
  rw [he,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity : Real.pi ^ Fintype.card I ≠ 0),ENNReal.ofReal_one,one_mul]
  apply lintegral_congr
  intro x
  exact mul_comm (ENNReal.ofReal ((‖x j‖ ^ 2)^a)) (ENNReal.ofReal (Real.exp (-directionLengthSq x)))

variable [LinearOrder I] {R : Type*} [Fintype R] [DecidableEq R]

theorem lintegral_schurFlagGaussianColumnMoment
    (Q : Matrix R I ℂ) (hQ : Qᴴ * Q = 1)
    (T : Matrix I I ℂ) (hT : T.IsUpperTriangular) (hDet : T.det ≠ 0)
    (j : I) (hj : ∀ i : I, i ≤ j) (a : ℕ) :
    (∫⁻ x : I → ℂ, ENNReal.ofReal ((‖x j‖ ^ 2) ^ a) *
      ENNReal.ofReal (Real.exp (-directionLengthSq ((Q*T) *ᵥ x)))) =
      ENNReal.ofReal (Real.pi ^ Fintype.card I / (‖T.det‖ ^ 2 * (‖T j j‖ ^ 2) ^ a)) *
        (a.factorial : ℝ≥0∞) := by
  let U := T⁻¹
  have hu : IsUnit T.det := isUnit_iff_ne_zero.mpr hDet
  have hU : U.IsUpperTriangular := by
    change T⁻¹.IsUpperTriangular
    exact upperTriangular_nonsing_inv T hT
  have hUDet : U.det ≠ 0 := by
    simp [U,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,hDet]
  have hDiag : U j j = (T j j)⁻¹ := by
    have h := upperTriangular_mul_apply_diag T U hT hU j
    change (T * T⁻¹) j j = T j j * U j j at h
    rw [Matrix.mul_nonsing_inv T hu,Matrix.one_apply_eq] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hTail (x : I → ℂ) : (U *ᵥ x) j = U j j * x j := by
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single j]
    · intro i _ hi
      rw [hU (lt_of_le_of_ne (hj i) hi),zero_mul]
    · simp
  let F (x : I → ℂ) := ENNReal.ofReal ((‖x j‖ ^ 2) ^ a) *
    ENNReal.ofReal (Real.exp (-directionLengthSq ((Q*T) *ᵥ x)))
  have hMom : Measurable (fun x : I → ℂ ↦ ENNReal.ofReal ((‖x j‖ ^ 2) ^ a)) :=
    ENNReal.measurable_ofReal.comp (((measurable_pi_apply j).norm.pow_const _).pow_const _)
  have hExp : Measurable (fun x : I → ℂ ↦
      ENNReal.ofReal (Real.exp (-directionLengthSq ((Q*T) *ᵥ x)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((continuous_directionLengthSq.measurable.comp (continuous_const.matrix_mulVec continuous_id).measurable).neg))
  have hF : Measurable F := hMom.mul hExp
  have hNorm (x : I → ℂ) : F (U *ᵥ x) =
      ENNReal.ofReal (((‖T j j‖ ^ 2) ^ a)⁻¹) *
        (ENNReal.ofReal ((‖x j‖ ^ 2) ^ a) * ENNReal.ofReal (Real.exp (-directionLengthSq x))) := by
    have hx : (Q*T) *ᵥ (U *ᵥ x) = Q *ᵥ x := by
      rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,show T * U = 1 from Matrix.mul_nonsing_inv T hu,Matrix.mul_one]
    unfold F
    rw [hx,directionLengthSq_mulVec_of_star_mul_eq_one Q hQ,hTail,hDiag,norm_mul,norm_inv,mul_pow,mul_pow,
      inv_pow,inv_pow,ENNReal.ofReal_mul (by positivity),mul_assoc]
  change (∫⁻ x, F x) = _
  rw [lintegral_complexMatrix_mulVec U hUDet hF]
  simp_rw [hNorm]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_standardGaussianCoordinateMoment]
  rw [show U.det = T.det⁻¹ by rw [show U = T⁻¹ from rfl,Matrix.det_nonsing_inv,Ring.inverse_eq_inv],
    norm_inv,inv_pow,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [div_eq_mul_inv,mul_inv]
  ring

end NHBandPoisson

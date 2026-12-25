module

public import PeriodicBands.GraphVolumeProduct
public import PeriodicBands.KernelSchurFactorization

/-! # Exact graph volume of an actual invertible matrix inverse -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem inverse_graphLogVolume_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : IsUnit A) :
    graphLogVolume A⁻¹ = graphLogVolume A - Real.log ‖A.det‖ := by
  have hUnit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hInvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hUnit
  have hStarCancel : A.conjTranspose * A⁻¹.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hInvA, Matrix.conjTranspose_one]
  have hFactor : A.conjTranspose * (1 + A⁻¹.conjTranspose * A⁻¹) * A = 1 + A.conjTranspose * A := by
    calc
      _ = A.conjTranspose * A + (A.conjTranspose * A⁻¹.conjTranspose) * (A⁻¹ * A) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        congr 1
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hStarCancel, hInvA, Matrix.one_mul]; abel
  have hCoefficient : A.conjTranspose.det * A.det = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_conjTranspose]
    simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hDet : (1 + A.conjTranspose * A).det =
      ((‖A.det‖ ^ 2 : ℝ) : ℂ) * (1 + A⁻¹.conjTranspose * A⁻¹).det := by
    calc
      _ = (A.conjTranspose * (1 + A⁻¹.conjTranspose * A⁻¹) * A).det := congrArg Matrix.det hFactor.symm
      _ = (A.conjTranspose.det * A.det) * (1 + A⁻¹.conjTranspose * A⁻¹).det := by
        rw [Matrix.det_mul, Matrix.det_mul]
        ring
      _ = _ := by rw [hCoefficient]
  have hReal : gramEnergy A = ‖A.det‖ ^ 2 * gramEnergy A⁻¹ := by
    have h := congrArg Complex.re hDet
    simpa only [gramEnergy, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
  have hNorm : 0 < ‖A.det‖ := norm_pos_iff.mpr hUnit.ne_zero
  have hLog := congrArg Real.log hReal
  rw [Real.log_mul (sq_pos_of_pos hNorm).ne' (gramEnergy_pos A⁻¹).ne', Real.log_pow] at hLog
  simp only [graphLogVolume_eq_half_log_gramEnergy]
  linarith

end PeriodicBands

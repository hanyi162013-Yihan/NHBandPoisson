module

public import PeriodicBands.RightInverseGramBound

/-! # Multiplication by an actual orthonormal frame contracts noise energy -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

theorem rectangular_row_gram_trace_energy (A : Matrix ι κ ℂ) :
    (A * A.conjTranspose).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.trace_mul_comm, rectangular_gram_trace_energy]

theorem orthonormal_frame_range_projection (Q : Matrix κ ν ℂ) (hQ : Q.conjTranspose * Q = 1) :
    IsStarProjection (Q * Q.conjTranspose) := by
  refine ⟨?_, ?_⟩
  · change (Q * Q.conjTranspose) * (Q * Q.conjTranspose) = Q * Q.conjTranspose
    calc
      _ = Q * (Q.conjTranspose * Q) * Q.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.mul_one]
  · change (Q * Q.conjTranspose).conjTranspose = Q * Q.conjTranspose
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem orthonormal_frame_noise_energy_le (Z : Matrix ι κ ℂ) (Q : Matrix κ ν ℂ)
    (hQ : Q.conjTranspose * Q = 1) :
    (∑ i, ∑ j, ‖(Z * Q) i j‖ ^ 2) ≤ ∑ i, ∑ j, ‖Z i j‖ ^ 2 := by
  have hP := orthonormal_frame_range_projection Q hQ
  have hComplement : (1 - Q * Q.conjTranspose).PosSemidef := hP.one_sub.nonneg.posSemidef
  have hPositive := hComplement.mul_mul_conjTranspose_same Z
  have hEq : Z * (1 - Q * Q.conjTranspose) * Z.conjTranspose =
      Z * Z.conjTranspose - (Z * Q) * (Z * Q).conjTranspose := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.conjTranspose_mul]
    congr 1
    simp only [Matrix.mul_assoc]
  rw [hEq] at hPositive
  have h := (RCLike.nonneg_iff.mp hPositive.trace_nonneg).1
  simp only [Matrix.trace_sub, RCLike.re_eq_complex_re, Complex.sub_re, sub_nonneg,
    rectangular_row_gram_trace_energy] at h
  exact h

end PeriodicBands

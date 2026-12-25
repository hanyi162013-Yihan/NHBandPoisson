module

public import PeriodicBands.HadamardRowBound
public import PeriodicBands.PolarFrameGeometry

/-! # Hadamard bounds graph energy by the product of augmented row energies -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem row_gram_diagonal_eq_energy {m w : ℕ} (Z : Matrix (Fin m) (Fin w) ℂ) (i : Fin m) :
    ((Z * Z.conjTranspose) i i).re = ∑ j, ‖Z i j‖ ^ 2 := by
  have h : (Z * Z.conjTranspose) i i = ((∑ j, ‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      ← Complex.ofReal_sum, Complex.normSq_eq_norm_sq]
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

theorem positive_definite_det_diagonal_hadamard {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (hH : H.PosDef) : H.det.re ≤ ∏ i, (H i i).re := by
  let S := CFC.sqrt H
  have hS : S.PosDef := hH.isStrictlyPositive.sqrt.posDef
  have hSquare : S * S.conjTranspose = H := by
    rw [hS.isHermitian]
    exact CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hEnergy : H.det.re = ‖S.det‖ ^ 2 := by
    rw [← hSquare]
    exact square_gram_determinant_real S
  have hDiag (i : Fin m) : (∑ j, ‖S i j‖ ^ 2) = (H i i).re := by
    rw [← row_gram_diagonal_eq_energy, hSquare]
  have hRadii : (∏ i, complexRowRadius S i) ^ 2 = ∏ i, (H i i).re := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [complexRowRadius, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), hDiag]
  exact hEnergy.trans_le ((pow_le_pow_left₀ (norm_nonneg _) (complex_matrix_hadamard_row_bound S) 2).trans_eq hRadii)

theorem rectangular_graph_energy_hadamard {m w : ℕ} (Z : Matrix (Fin m) (Fin w) ℂ) :
    (1 + Z * Z.conjTranspose).det.re ≤ ∏ i, (1 + ∑ j, ‖Z i j‖ ^ 2) := by
  have h := positive_definite_det_diagonal_hadamard (1 + Z * Z.conjTranspose)
    (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose Z))
  simpa only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re,
    row_gram_diagonal_eq_energy] using h

theorem exp_twice_rectangular_graph_volume {m w : ℕ} (Z : Matrix (Fin m) (Fin w) ℂ) :
    Real.exp (2 * rectangularGraphLogVolume Z) = (1 + Z * Z.conjTranspose).det.re := by
  have hPos := (RCLike.pos_iff.mp
    (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose Z)).det_pos).1
  simp only [RCLike.re_eq_complex_re] at hPos
  have hExponent : 2 * rectangularGraphLogVolume Z = Real.log (1 + Z * Z.conjTranspose).det.re := by
    unfold rectangularGraphLogVolume
    ring
  exact (congrArg Real.exp hExponent).trans (Real.exp_log hPos)

end PeriodicBands

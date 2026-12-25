module

public import PeriodicBands.GraphVolumeProduct
public import Mathlib.Analysis.Matrix.PosDef

/-! # Graph volume is bounded by half the actual noise energy -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem hermitian_det_one_add_eigenproduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    (1 + H).det = ∏ i, (1 + (RCLike.ofReal (hH.eigenvalues i) : ℂ)) := by
  let U := hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hSpec : H = (U : Matrix ι ι ℂ) * D * star (U : Matrix ι ι ℂ) := by
    simpa only [U, D, Function.comp_def, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hUnit : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := U.property.2
  have hEq : 1 + H = (U : Matrix ι ι ℂ) * (1 + D) * star (U : Matrix ι ι ℂ) := by
    rw [mul_add, add_mul, mul_one, hUnit, ← hSpec]
  rw [hEq, Matrix.det_mul, Matrix.det_mul]
  have hDetUnit : Matrix.det (U : Matrix ι ι ℂ) * Matrix.det (star (U : Matrix ι ι ℂ)) = 1 := by
    rw [← Matrix.det_mul, hUnit, Matrix.det_one]
  calc
    _ = (Matrix.det (U : Matrix ι ι ℂ) * Matrix.det (star (U : Matrix ι ι ℂ))) * Matrix.det (1 + D) := by ring
    _ = Matrix.det (1 + D) := by rw [hDetUnit, one_mul]
    _ = _ := by
      change Matrix.det (1 + diagonal (RCLike.ofReal ∘ hH.eigenvalues)) = _
      rw [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
      rfl

theorem positive_det_one_add_le_exp_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.PosSemidef) :
    (Matrix.det (1 + H)).re ≤ Real.exp H.trace.re := by
  have hTrace : H.trace.re = ∑ i, hH.isHermitian.eigenvalues i := by
    rw [hH.isHermitian.trace_eq_sum_eigenvalues, ← Complex.reCLM_apply, map_sum]
    simp only [Complex.reCLM_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  have hDet := congrArg Complex.re (hermitian_det_one_add_eigenproduct H hH.isHermitian)
  have hRe : (Matrix.det (1 + H)).re = ∏ i, (1 + hH.isHermitian.eigenvalues i) := by
    have hComplex : (∏ i, (1 + (RCLike.ofReal (hH.isHermitian.eigenvalues i) : ℂ))) =
        RCLike.ofReal (∏ i, (1 + hH.isHermitian.eigenvalues i)) := by
      rw [RCLike.ofReal_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [RCLike.ofReal_add, RCLike.ofReal_one]
    rw [hComplex] at hDet
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] using hDet
  rw [hRe, hTrace, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _; have h := hH.eigenvalues_nonneg i; linarith
  · intro i _; simpa only [add_comm] using Real.add_one_le_exp (hH.isHermitian.eigenvalues i)

theorem complex_gram_trace_energy {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    (A.conjTranspose * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  rw [← Complex.reCLM_apply, map_sum]
  simp only [map_sum, Complex.reCLM_apply, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_comm]

theorem graphLogVolume_le_half_energy {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) : graphLogVolume A ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) / 2 := by
  have h := positive_det_one_add_le_exp_trace (A.conjTranspose * A)
    (Matrix.posSemidef_conjTranspose_mul_self A)
  have hLog := Real.log_le_log (gramEnergy_pos A) h
  rw [Real.log_exp, complex_gram_trace_energy] at hLog
  rw [graphLogVolume_eq_half_log_gramEnergy]
  linarith

end PeriodicBands

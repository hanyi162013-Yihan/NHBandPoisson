module

public import PeriodicBands.GraphVolumeEnergy

/-! # Scalar identity shifts in an actual Hermitian spectral decomposition -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem hermitian_det_smul_one_add_eigenproduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (c : ℂ) :
    (c • (1 : Matrix ι ι ℂ) + H).det = ∏ i, (c + (RCLike.ofReal (hH.eigenvalues i) : ℂ)) := by
  let U := hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hSpec : H = (U : Matrix ι ι ℂ) * D * star (U : Matrix ι ι ℂ) := by
    simpa only [U, D, Function.comp_def, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hUnit : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := U.property.2
  have hEq : c • (1 : Matrix ι ι ℂ) + H =
      (U : Matrix ι ι ℂ) * (c • 1 + D) * star (U : Matrix ι ι ℂ) := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hUnit, ← hSpec]
  rw [hEq, Matrix.det_mul, Matrix.det_mul]
  have hDetUnit : Matrix.det (U : Matrix ι ι ℂ) * Matrix.det (star (U : Matrix ι ι ℂ)) = 1 := by
    rw [← Matrix.det_mul, hUnit, Matrix.det_one]
  calc
    _ = (Matrix.det (U : Matrix ι ι ℂ) * Matrix.det (star (U : Matrix ι ι ℂ))) *
        Matrix.det (c • 1 + D) := by ring
    _ = Matrix.det (c • 1 + D) := by rw [hDetUnit, one_mul]
    _ = _ := by
      change Matrix.det (c • 1 + diagonal (RCLike.ofReal ∘ hH.eigenvalues)) = _
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add, Matrix.det_diagonal]
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Function.comp_apply]

theorem hermitian_det_real_smul_one_add_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (c : ℝ) :
    (Matrix.det ((c : ℂ) • (1 : Matrix ι ι ℂ) + H)).re = ∏ i, (c + hH.eigenvalues i) := by
  have h := congrArg Complex.re (hermitian_det_smul_one_add_eigenproduct H hH (c : ℂ))
  simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_prod,
    Complex.ofReal_re] using h

theorem positive_det_two_one_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.PosSemidef) :
    (Matrix.det ((2 : ℂ) • (1 : Matrix ι ι ℂ) + H)).re ≤
      (2 : ℝ) ^ Fintype.card ι * (Matrix.det (1 + H)).re := by
  have hTwo := hermitian_det_real_smul_one_add_re H hH.isHermitian 2
  have hOne := hermitian_det_real_smul_one_add_re H hH.isHermitian 1
  norm_num only [Complex.ofReal_ofNat, Complex.ofReal_one, one_smul] at hTwo hOne
  rw [hTwo, hOne]
  calc
    (∏ i, (2 + hH.isHermitian.eigenvalues i)) ≤ ∏ i, (2 * (1 + hH.isHermitian.eigenvalues i)) := by
      apply Finset.prod_le_prod₀
      · intro i _; have h := hH.eigenvalues_nonneg i; linarith
      · intro i _; have h := hH.eigenvalues_nonneg i; linarith
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

end PeriodicBands

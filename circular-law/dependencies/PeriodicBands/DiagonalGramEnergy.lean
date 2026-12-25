module

public import PeriodicBands.MatrixGramIsometry
public import PeriodicBands.RankTwoGramDeterminant

/-! # A diagonal actual Gram matrix computes every vector energy from its coordinate-column energies -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2400000

theorem matrix_diagonal_gram_energy {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (v : κ → ℂ) (hGram : M.conjTranspose * M = Matrix.diagonal v)
    (x : EuclideanSpace ℂ κ) :
    ‖M.toEuclideanLin x‖ ^ 2 = ∑ i, (v i).re * ‖x i‖ ^ 2 := by
  have hInner := LinearMap.adjoint_inner_right M.toEuclideanLin x (M.toEuclideanLin x)
  rw [← LinearMap.comp_apply, ← to_euclidean_lin_adjoint_self, hGram] at hInner
  calc
    _ = (inner ℂ (M.toEuclideanLin x) (M.toEuclideanLin x)).re := by
      simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = (inner ℂ x ((Matrix.diagonal v).toEuclideanLin x)).re := congrArg Complex.re hInner.symm
    _ = _ := by
      rw [← euclidean_inner_dotProduct]
      change (∑ i, star (x i) * ((Matrix.diagonal v) *ᵥ (fun j => x j)) i).re = _
      simp only [Matrix.mulVec_diagonal]
      rw [← Complex.reCLM_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hEq : star (x i) * (v i * x i) = v i * ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
        rw [EllipticLaw.norm_sq_as_mul_conj]
        simp only [Complex.star_def]
        ring
      rw [hEq]
      simp only [Complex.reCLM_apply, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem matrix_diagonal_gram_column_energy {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (v : κ → ℂ) (hGram : M.conjTranspose * M = Matrix.diagonal v) (i : κ) :
    ‖M.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 = (v i).re := by
  rw [matrix_diagonal_gram_energy M v hGram]
  simp only [PiLp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

theorem matrix_diagonal_gram_energy_bounds {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (v : κ → ℂ) (hGram : M.conjTranspose * M = Matrix.diagonal v) {l u : ℝ}
    (hBounds : ∀ i : κ, l ≤ ‖M.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 ∧
      ‖M.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 ≤ u) (x : EuclideanSpace ℂ κ) :
    l * ‖x‖ ^ 2 ≤ ‖M.toEuclideanLin x‖ ^ 2 ∧ ‖M.toEuclideanLin x‖ ^ 2 ≤ u * ‖x‖ ^ 2 := by
  rw [matrix_diagonal_gram_energy M v hGram, EuclideanSpace.norm_sq_eq]
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (by simpa only [matrix_diagonal_gram_column_energy M v hGram] using (hBounds i).1) (sq_nonneg _))
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (by simpa only [matrix_diagonal_gram_column_energy M v hGram] using (hBounds i).2) (sq_nonneg _))

end PeriodicBands

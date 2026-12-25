module

public import PeriodicBands.EuclideanMatrixAlgebra
public import Mathlib.LinearAlgebra.Trace

/-! # Singular quantiles from the actual Hilbert--Schmidt energy -/

@[expose] public section
noncomputable section
open Module
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem symmetric_trace_eq_eigenvalue_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℂ E = n) :
    (LinearMap.trace ℂ E T).re = ∑ i : Fin n, hT.eigenvalues hn i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (hT.eigenvectorBasis hn).toBasis T,
    hT.toMatrix_eigenvectorBasis hn, Matrix.trace_diagonal, ← Complex.reCLM_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem matrix_singular_square_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    (∑ i : Fin (Fintype.card κ), matrixSingularValues A i ^ 2) =
      ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have hn : finrank ℂ (EuclideanSpace ℂ κ) = Fintype.card κ := by simp
  simp only [matrixSingularValues, A.toEuclideanLin.sq_singularValues_fin hn]
  rw [← symmetric_trace_eq_eigenvalue_sum _ A.toEuclideanLin.isSymmetric_adjoint_comp_self hn,
    ← to_euclidean_lin_adjoint_self, to_euclidean_lin_trace]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    ← Complex.reCLM_apply, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.reCLM_apply, Complex.star_def]
  rw [Complex.mul_re]
  simp only [Complex.conj_re, Complex.conj_im, Complex.sq_norm]
  simp only [Complex.normSq_apply]
  ring

theorem matrix_singular_energy_quantile {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) (i : ℕ) :
    ((i + 1 : ℕ) : ℝ) * matrixSingularValues A i ^ 2 ≤ ∑ j, ∑ k, ‖A j k‖ ^ 2 := by
  classical
  by_cases hi : Fintype.card κ ≤ i
  · have hZero : matrixSingularValues A i = 0 :=
      A.toEuclideanLin.singularValues_of_finrank_le (by simpa using hi)
    rw [hZero, zero_pow (by omega : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  · have hi' : i < Fintype.card κ := lt_of_not_ge hi
    let a : Fin (Fintype.card κ) := ⟨i, hi'⟩
    have hTerm : ∀ j ∈ Finset.Iic a,
        matrixSingularValues A i ^ 2 ≤ matrixSingularValues A j ^ 2 := by
      intro j hj
      have hji : j ≤ a := Finset.mem_Iic.mp hj
      have hjiNat : j.val ≤ i := hji
      exact pow_le_pow_left₀ (A.toEuclideanLin.singularValues_nonneg i)
        (A.toEuclideanLin.singularValues_antitone hjiNat) 2
    have h := (Finset.sum_le_sum hTerm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => sq_nonneg (matrixSingularValues A j)))
    simp only [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, a] at h
    exact h.trans_eq (matrix_singular_square_sum A)

theorem matrix_singular_hilbert_schmidt_scale {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ)
    {M q : ℕ} (hq : 0 < q) (hqM : q ≤ M) {H : ℝ} (hH : 0 ≤ H)
    (hEnergy : (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ H ^ 2 * M) :
    matrixSingularValues A q ≤ H * M / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hMR : (q : ℝ) ≤ M := by exact_mod_cast hqM
  have hs := A.toEuclideanLin.singularValues_nonneg q
  change 0 ≤ matrixSingularValues A q at hs
  have hQuant := (matrix_singular_energy_quantile A q).trans hEnergy
  have hOne : (q : ℝ) * matrixSingularValues A q ^ 2 ≤ H ^ 2 * M := by
    push_cast at hQuant
    nlinarith [sq_nonneg (matrixSingularValues A q)]
  have hTwo := mul_le_mul_of_nonneg_left hOne hqR.le
  have hThree := mul_le_mul_of_nonneg_left hMR (mul_nonneg (sq_nonneg H) (Nat.cast_nonneg M))
  have hSq : ((q : ℝ) * matrixSingularValues A q) ^ 2 ≤ (H * M) ^ 2 := by
    nlinarith
  have h := (sq_le_sq₀ (mul_nonneg hqR.le hs) (mul_nonneg hH (Nat.cast_nonneg M))).mp hSq
  exact (le_div_iff₀ hqR).mpr (by simpa only [mul_comm] using h)

end PeriodicBands

module

public import PeriodicBands.SpectralRayleighCoordinates
public import Mathlib.LinearAlgebra.Trace

/-! # Ordered positive eigenvalues and the trace of a left inverse

Diagonalizing the actual inverse in the positive operator's spectral
basis proves the negative second moment identity and its quantile bound.
-/

@[expose] public section
noncomputable section
open Module
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem symmetric_left_inverse_spectral (T S : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hLeft : S ∘ₗ T = LinearMap.id) {n : ℕ} (hn : finrank ℂ E = n) :
    (∀ i : Fin n, hT.eigenvalues hn i ≠ 0) ∧
      (LinearMap.trace ℂ E S).re = ∑ i : Fin n, (hT.eigenvalues hn i)⁻¹ := by
  classical
  let b := hT.eigenvectorBasis hn
  have hST (x : E) : S (T x) = x := by
    have h := congrArg (fun f : E →ₗ[ℂ] E => f x) hLeft
    exact h
  have hEigen (i : Fin n) : T (b i) = (hT.eigenvalues hn i : ℂ) • b i := by
    exact hT.apply_eigenvectorBasis hn i
  have hCNe (i : Fin n) : (hT.eigenvalues hn i : ℂ) ≠ 0 := by
    intro hZero
    have hEigenI := hEigen i
    change T (b i) = (hT.eigenvalues hn i : ℂ) • b i at hEigenI
    rw [hZero, zero_smul] at hEigenI
    have h := hST (b i)
    rw [hEigenI, map_zero] at h
    exact b.toBasis.ne_zero i h.symm
  have hNe (i : Fin n) : hT.eigenvalues hn i ≠ 0 := by
    intro h
    apply hCNe i
    simp [h]
  have hApply (i : Fin n) : S (b i) = ((hT.eigenvalues hn i : ℂ)⁻¹) • b i := by
    calc
      S (b i) = (hT.eigenvalues hn i : ℂ)⁻¹ • ((hT.eigenvalues hn i : ℂ) • S (b i)) := by
        rw [smul_smul, inv_mul_cancel₀ (hCNe i), one_smul]
      _ = (hT.eigenvalues hn i : ℂ)⁻¹ • S (T (b i)) := by rw [hEigen, map_smul]
      _ = _ := by rw [hST]
  have hMatrix : LinearMap.toMatrix b.toBasis b.toBasis S =
      Matrix.diagonal (fun i : Fin n => (hT.eigenvalues hn i : ℂ)⁻¹) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (b.toBasis.repr (S (b j))) i = _
    rw [hApply]
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
  refine ⟨hNe, ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis S, hMatrix, Matrix.trace_diagonal,
    ← Complex.reCLM_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem positive_left_inverse_eigenvalue_quantile (T S : E →ₗ[ℂ] E) (hT : T.IsPositive)
    (hLeft : S ∘ₗ T = LinearMap.id) {n : ℕ} (hn : finrank ℂ E = n) (i : Fin n) :
    ((n - i.val : ℕ) : ℝ) ≤ (LinearMap.trace ℂ E S).re * hT.isSymmetric.eigenvalues hn i := by
  classical
  obtain ⟨hNe, hTrace⟩ := symmetric_left_inverse_spectral T S hT.isSymmetric hLeft hn
  have hPos (j : Fin n) : 0 < hT.isSymmetric.eigenvalues hn j :=
    lt_of_le_of_ne (hT.nonneg_eigenvalues hn j) (Ne.symm (hNe j))
  have hTerm (j : Fin n) (hj : j ∈ Finset.Ici i) :
      (hT.isSymmetric.eigenvalues hn i)⁻¹ ≤ (hT.isSymmetric.eigenvalues hn j)⁻¹ :=
    inv_le_inv₀ (hPos i) (hPos j) |>.mpr
      (hT.isSymmetric.eigenvalues_antitone hn (Finset.mem_Ici.mp hj))
  have hSum := Finset.sum_le_sum hTerm
  have hSub : (∑ j ∈ Finset.Ici i, (hT.isSymmetric.eigenvalues hn j)⁻¹) ≤
      ∑ j : Fin n, (hT.isSymmetric.eigenvalues hn j)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (inv_pos.mpr (hPos j)).le)
  have hBound := hSum.trans hSub
  simp only [Finset.sum_const, Fin.card_Ici, nsmul_eq_mul] at hBound
  rw [← hTrace] at hBound
  have h := mul_le_mul_of_nonneg_right hBound (hPos i).le
  simpa only [mul_assoc, inv_mul_cancel₀ (hNe i), mul_one] using h

end PeriodicBands

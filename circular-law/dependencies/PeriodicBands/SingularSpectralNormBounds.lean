module

public import PeriodicBands.SingularValueComparison
public import PeriodicBands.LeastSingularVector

/-! # Norm bounds on ordered singular spectral subspaces -/

@[expose] public section
noncomputable section
open Module
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem singular_spectral_prefix_norm_lower (T : E →ₗ[ℂ] F) {n : ℕ} (hn : finrank ℂ E = n)
    (i : Fin n) (x : E)
    (hx : ∀ j : Fin n, i < j → (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).repr x j = 0) :
    T.singularValues i * ‖x‖ ≤ ‖T x‖ := by
  have h := symmetric_rayleigh_prefix_lower _ T.isSymmetric_adjoint_comp_self hn i x hx
  rw [adjoint_self_rayleigh_eq_norm_sq, ← T.sq_singularValues_fin hn i] at h
  apply (sq_le_sq₀ (mul_nonneg (T.singularValues_nonneg i) (norm_nonneg _)) (norm_nonneg _)).mp
  simpa only [mul_pow] using h

theorem singular_spectral_suffix_norm_upper (T : E →ₗ[ℂ] F) {n : ℕ} (hn : finrank ℂ E = n)
    (i : Fin n) (x : E)
    (hx : ∀ j : Fin n, j < i → (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).repr x j = 0) :
    ‖T x‖ ≤ T.singularValues i * ‖x‖ := by
  have h := symmetric_rayleigh_suffix_upper _ T.isSymmetric_adjoint_comp_self hn i x hx
  rw [adjoint_self_rayleigh_eq_norm_sq, ← T.sq_singularValues_fin hn i] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (T.singularValues_nonneg i) (norm_nonneg _))).mp
  simpa only [mul_pow] using h

theorem least_singular_image_lower {m w : ℕ} (hw : 0 < w) (A : Matrix (Fin m) (Fin w) ℂ)
    (x : EuclideanSpace ℂ (Fin w)) :
    matrixSingularValues A (w - 1) * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  have hn : finrank ℂ (EuclideanSpace ℂ (Fin w)) = w := by simp
  apply singular_spectral_prefix_norm_lower A.toEuclideanLin (n := w) hn ⟨w - 1, by omega⟩ x
  intro j hj
  have hji : w - 1 < j.val := hj
  have hjw : j.val < w := by simpa only [hn] using j.isLt
  omega

end PeriodicBands

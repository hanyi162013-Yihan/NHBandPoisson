module

public import PeriodicBands.SingularLowRankTruncation

/-! # Singular-value bounds with a bounded factor or a contraction -/

@[expose] public section
noncomputable section
open Module
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem singular_value_le_operator_norm (S : E →ₗ[ℂ] F) (i : ℕ) :
    S.singularValues i ≤ ‖S.toContinuousLinearMap‖ := by
  apply singular_value_le_of_low_rank_approximation S (0 : E →ₗ[ℂ] F) i
    (by rw [LinearMap.range_zero]; simp) (norm_nonneg _)
  intro x
  simpa using S.toContinuousLinearMap.le_opNorm x

theorem singular_value_precomp_contraction_le (S : E →ₗ[ℂ] F) (T : G →ₗ[ℂ] E)
    (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (i : ℕ) :
    (S ∘ₗ T).singularValues i ≤ S.singularValues i := by
  obtain ⟨R, hR, hSR⟩ := singular_value_has_low_rank_approximation S i
  apply singular_value_le_of_low_rank_approximation (S ∘ₗ T) (R ∘ₗ T) i
    ((linear_map_rank_comp_le_left R T).trans hR) (S.singularValues_nonneg i)
  intro x
  exact (hSR (T x)).trans (mul_le_mul_of_nonneg_left (hT x) (S.singularValues_nonneg i))

theorem singular_value_postcomp_contraction_le (S : E →ₗ[ℂ] F) (T : F →ₗ[ℂ] G)
    (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (i : ℕ) :
    (T ∘ₗ S).singularValues i ≤ S.singularValues i := by
  apply singular_values_mono_of_norm
  intro x
  exact hT (S x)

theorem singular_value_comp_left_norm_le (S : E →ₗ[ℂ] F) (T : G →ₗ[ℂ] E) (i : ℕ) :
    (S ∘ₗ T).singularValues i ≤ ‖S.toContinuousLinearMap‖ * T.singularValues i := by
  obtain ⟨R, hR, hTR⟩ := singular_value_has_low_rank_approximation T i
  apply singular_value_le_of_low_rank_approximation (S ∘ₗ T) (S ∘ₗ R) i
    ((linear_map_rank_comp_le_right S R).trans hR)
    (mul_nonneg (norm_nonneg _) (T.singularValues_nonneg i))
  intro x
  calc
    ‖(S ∘ₗ T) x - (S ∘ₗ R) x‖ = ‖S (T x - R x)‖ := by rw [map_sub]; rfl
    _ ≤ ‖S.toContinuousLinearMap‖ * ‖T x - R x‖ := S.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖S.toContinuousLinearMap‖ * (T.singularValues i * ‖x‖) :=
      mul_le_mul_of_nonneg_left (hTR x) (norm_nonneg _)
    _ = _ := by ring

theorem singular_value_comp_right_norm_le (S : E →ₗ[ℂ] F) (T : G →ₗ[ℂ] E) (i : ℕ) :
    (S ∘ₗ T).singularValues i ≤ S.singularValues i * ‖T.toContinuousLinearMap‖ := by
  obtain ⟨R, hR, hSR⟩ := singular_value_has_low_rank_approximation S i
  apply singular_value_le_of_low_rank_approximation (S ∘ₗ T) (R ∘ₗ T) i
    ((linear_map_rank_comp_le_left R T).trans hR)
    (mul_nonneg (S.singularValues_nonneg i) (norm_nonneg _))
  intro x
  calc
    _ ≤ S.singularValues i * ‖T x‖ := hSR (T x)
    _ ≤ S.singularValues i * (‖T.toContinuousLinearMap‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (T.toContinuousLinearMap.le_opNorm x) (S.singularValues_nonneg i)
    _ = _ := by ring

end PeriodicBands

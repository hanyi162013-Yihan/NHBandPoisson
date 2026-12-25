module

public import PeriodicBands.SingularLowRankTruncation

/-! # Ordered singular-value bounds for sums and products

Spectral low-rank truncation and its minimax converse give the two Weyl
inequalities used in the finite-block inverse expansion of Lemma C.10.
The indexing is zero-based, so the output index is i+j.
-/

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

theorem singular_value_add_le (S T : E →ₗ[ℂ] F) (i j : ℕ) :
    (S + T).singularValues (i + j) ≤ S.singularValues i + T.singularValues j := by
  obtain ⟨R, hR, hSR⟩ := singular_value_has_low_rank_approximation S i
  obtain ⟨U, hU, hTU⟩ := singular_value_has_low_rank_approximation T j
  apply singular_value_le_of_low_rank_approximation (S + T) (R + U) (i + j)
    ((linear_map_rank_add_le R U).trans (Nat.add_le_add hR hU))
    (add_nonneg (S.singularValues_nonneg i) (T.singularValues_nonneg j))
  intro x
  calc
    ‖(S + T) x - (R + U) x‖ = ‖(S x - R x) + (T x - U x)‖ := by
      congr 1
      simp only [LinearMap.add_apply]
      abel
    _ ≤ ‖S x - R x‖ + ‖T x - U x‖ := norm_add_le _ _
    _ ≤ S.singularValues i * ‖x‖ + T.singularValues j * ‖x‖ := add_le_add (hSR x) (hTU x)
    _ = _ := by ring

theorem singular_value_comp_le {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    (S : E →ₗ[ℂ] F) (T : G →ₗ[ℂ] E) (i j : ℕ) :
    (S ∘ₗ T).singularValues (i + j) ≤ S.singularValues i * T.singularValues j := by
  obtain ⟨R, hR, hSR⟩ := singular_value_has_low_rank_approximation S i
  obtain ⟨U, hU, hTU⟩ := singular_value_has_low_rank_approximation T j
  let V := R ∘ₗ T + (S - R) ∘ₗ U
  have hRank : finrank ℂ V.range ≤ i + j :=
    (linear_map_rank_add_le _ _).trans (Nat.add_le_add
      ((linear_map_rank_comp_le_left R T).trans hR) ((linear_map_rank_comp_le_right (S - R) U).trans hU))
  apply singular_value_le_of_low_rank_approximation (S ∘ₗ T) V (i + j) hRank
    (mul_nonneg (S.singularValues_nonneg i) (T.singularValues_nonneg j))
  intro x
  have hEq : (S ∘ₗ T) x - V x = S (T x - U x) - R (T x - U x) := by
    simp only [V, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_sub]
    abel
  rw [hEq]
  calc
    _ ≤ S.singularValues i * ‖T x - U x‖ := hSR (T x - U x)
    _ ≤ S.singularValues i * (T.singularValues j * ‖x‖) :=
      mul_le_mul_of_nonneg_left (hTU x) (S.singularValues_nonneg i)
    _ = _ := by ring

end PeriodicBands

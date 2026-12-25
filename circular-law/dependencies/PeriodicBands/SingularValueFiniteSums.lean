module

public import PeriodicBands.SingularValueWeyl
public import PeriodicBands.SingularValueCompositionBounds

/-! # Allocating a singular-value index to every term of a finite sum -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem singular_values_neg_eq (T : E →ₗ[ℂ] F) (i : ℕ) :
    (-T).singularValues i = T.singularValues i := by
  apply le_antisymm
  · apply singular_values_mono_of_norm
    intro x
    simp
  · apply singular_values_mono_of_norm
    intro x
    simp

theorem singular_value_finset_sum_le {ι : Type*} (s : Finset ι)
    (T : ι → E →ₗ[ℂ] F) (a : ι → ℕ) :
    (∑ k ∈ s, T k).singularValues (∑ k ∈ s, a k) ≤ ∑ k ∈ s, (T k).singularValues (a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LinearMap.singularValues_zero]
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (singular_value_add_le _ _ _ _).trans (add_le_add le_rfl ih)

theorem singular_value_finset_sum_uniform_le {ι : Type*} (s : Finset ι)
    (T : ι → E →ₗ[ℂ] F) (a : ℕ) {K : ℝ}
    (hT : ∀ k ∈ s, (T k).singularValues a ≤ K) :
    (∑ k ∈ s, T k).singularValues (s.card * a) ≤ s.card * K := by
  have h := singular_value_finset_sum_le s T (fun _ => a)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans (by simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hT)

end PeriodicBands

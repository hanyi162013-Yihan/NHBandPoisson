module

public import NHBandPoisson.GinibreDisjointIntervalSupport

/-! The supremum over disjoint weighted intervals is Lipschitz in
the ambient row, with a constant independent of the number of intervals. -/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ginibreLinearSupport (A : Set E) (x : E) : ℝ :=
  sSup ((fun a ↦ ⟪x, a⟫_ℝ) '' A)

theorem bddAbove_ginibreLinearSupport_values {A : Set E} {R : ℝ}
    (hA : ∀ a∈A, ‖a‖≤R) (x : E) :
    BddAbove ((fun a ↦ ⟪x, a⟫_ℝ) '' A) := by
  refine ⟨‖x‖*R,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hA a ha) (norm_nonneg _)))

theorem ginibreLinearSupport_sub_le {A : Set E} (hA : A.Nonempty) {R : ℝ}
    (hR : ∀ a∈A, ‖a‖≤R) (x y : E) :
    ginibreLinearSupport A x≤ginibreLinearSupport A y+R*‖x-y‖ := by
  apply csSup_le (hA.image _)
  rintro _ ⟨a,ha,rfl⟩
  have he : ⟪x, a⟫_ℝ-⟪y, a⟫_ℝ≤R*‖x-y‖ := by
    rw [← inner_sub_left,mul_comm R]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hR a ha) (norm_nonneg _)))
  have hy : ⟪y, a⟫_ℝ≤ginibreLinearSupport A y :=
    le_csSup (bddAbove_ginibreLinearSupport_values hR y) ⟨a,ha,rfl⟩
  linarith only [he,hy]

theorem lipschitzWith_ginibreLinearSupport {A : Set E} (hA : A.Nonempty) {R : ℝ≥0}
    (hR : ∀ a∈A, ‖a‖≤R) : LipschitzWith R (ginibreLinearSupport A) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,dist_eq_norm]
  apply abs_le.mpr
  have h₁ := ginibreLinearSupport_sub_le hA hR x y
  have h₂ := ginibreLinearSupport_sub_le hA hR y x
  rw [norm_sub_rev y x] at h₂
  exact ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem lipschitzWith_ginibreDisjointIntervalSupport
    {I U V : Type*} [Fintype I] [DecidableEq I] [Fintype U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : I → V →L[ℝ] EuclideanSpace ℝ U) (J : Set (Finset I)) (j : ℕ) :
    LipschitzWith (Real.sqrt (Fintype.card I:ℝ)).toNNReal
      (ginibreLinearSupport (ginibreDisjointIntervalVectors B J j)) := by
  apply lipschitzWith_ginibreLinearSupport (ginibreDisjointIntervalVectors_nonempty B J j)
  intro a ha
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact norm_le_of_mem_ginibreDisjointIntervalVectors B J j ha

end NHBandPoisson

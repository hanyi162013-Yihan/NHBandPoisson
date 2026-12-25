module

public import PeriodicBands.CoordinateTruncation

/-! # Sparse image bounds force many large coordinates in every kernel unit vector

The homogeneous sparse estimate avoids normalizing the truncated vector.
One triangle inequality and the original kernel equation suffice.
-/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def SparseImageLowerBound {w : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : EuclideanSpace ℂ (Fin w) →L[ℂ] F) (k : ℕ) (γ : ℝ) : Prop :=
  ∀ S : Finset (Fin w), S.card ≤ k → ∀ x : EuclideanSpace ℂ (Fin w),
    (∀ i, i ∉ S → x i = 0) → γ * ‖x‖ ≤ ‖T x‖

theorem kernel_unit_has_many_large_coordinates {w k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : EuclideanSpace ℂ (Fin w) →L[ℂ] F) {γ M β : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (hSparse : SparseImageLowerBound T k γ) (hT : ‖T‖ ≤ M)
    (hThreshold : (M + γ) * (Real.sqrt (w : ℝ) * β) < γ)
    (v : EuclideanSpace ℂ (Fin w)) (hv : ‖v‖ = 1) (hKer : T v = 0) :
    k ≤ ((Finset.univ : Finset (Fin w)).filter (fun i => β ≤ ‖v i‖)).card := by
  classical
  let S := (Finset.univ : Finset (Fin w)).filter (fun i => β ≤ ‖v i‖)
  by_contra hCount
  have hCard : S.card ≤ k := (Nat.lt_of_not_ge hCount).le
  let u := truncateCoordinates S v
  have hError : ‖v - u‖ ≤ Real.sqrt (w : ℝ) * β := by
    apply coordinate_truncation_error_bound S v hβ
    intro i hi
    have hNot : ¬β ≤ ‖v i‖ := by
      intro h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    exact (lt_of_not_ge hNot).le
  have hSparseU : γ * ‖u‖ ≤ ‖T u‖ :=
    hSparse S hCard u (truncateCoordinates_supported S v)
  have hImage : ‖T u‖ ≤ M * ‖v - u‖ := by
    have hEq : T u = T (u - v) := by rw [map_sub, hKer, sub_zero]
    rw [hEq]
    apply (T.le_opNorm (u - v)).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hT (norm_nonneg _)
  have hTriangle : (1 : ℝ) ≤ ‖u‖ + ‖v - u‖ := by
    rw [← hv]
    have hSplit : v = u + (v - u) := by abel
    exact (congrArg norm hSplit).trans_le (norm_add_le _ _)
  have hContradiction : γ < γ := by
    calc
      γ = γ * 1 := by ring
      _ ≤ γ * (‖u‖ + ‖v - u‖) := mul_le_mul_of_nonneg_left hTriangle hγ.le
      _ ≤ (M + γ) * ‖v - u‖ := by nlinarith [hSparseU.trans hImage]
      _ ≤ (M + γ) * (Real.sqrt (w : ℝ) * β) :=
        mul_le_mul_of_nonneg_left hError (add_nonneg hM hγ.le)
      _ < γ := hThreshold
  exact (lt_irrefl γ) hContradiction

theorem kernel_unit_large_coordinates_explicit {w k : ℕ} (hw : 0 < w) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : EuclideanSpace ℂ (Fin w) →L[ℂ] F) {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    (hSparse : SparseImageLowerBound T k γ) (hT : ‖T‖ ≤ M)
    (v : EuclideanSpace ℂ (Fin w)) (hv : ‖v‖ = 1) (hKer : T v = 0) :
    k ≤ ((Finset.univ : Finset (Fin w)).filter
      (fun i => γ / (2 * Real.sqrt (w : ℝ) * (M + γ)) ≤ ‖v i‖)).card := by
  have hRoot : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hw)
  have hSum : 0 < M + γ := add_pos_of_nonneg_of_pos hM hγ
  apply kernel_unit_has_many_large_coordinates T hγ hM (by positivity) hSparse hT ?_ v hv hKer
  have hEq : (M + γ) * (Real.sqrt (w : ℝ) * (γ / (2 * Real.sqrt (w : ℝ) * (M + γ)))) = γ / 2 := by
    field_simp [hRoot.ne', hSum.ne']
    <;> ring
  rw [hEq]
  linarith

end PeriodicBands

module

public import PeriodicBands.KernelIncompressibility

/-! # A small image also forces many quantitatively large coordinates -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem near_kernel_unit_has_many_large_coordinates {w k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : EuclideanSpace ℂ (Fin w) →L[ℂ] F) {γ M β ε : ℝ}
    (hγ : 0 < γ) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (hSparse : SparseImageLowerBound T k γ) (hT : ‖T‖ ≤ M)
    (hThreshold : (M + γ) * (Real.sqrt (w : ℝ) * β) + ε < γ)
    (v : EuclideanSpace ℂ (Fin w)) (hv : ‖v‖ = 1) (hImage : ‖T v‖ ≤ ε) :
    k ≤ ((Finset.univ : Finset (Fin w)).filter (fun i => β ≤ ‖v i‖)).card := by
  classical
  let S := (Finset.univ : Finset (Fin w)).filter (fun i => β ≤ ‖v i‖)
  by_contra hCount
  have hCard : S.card ≤ k := (Nat.lt_of_not_ge hCount).le
  let u := truncateCoordinates S v
  have hError : ‖v - u‖ ≤ Real.sqrt (w : ℝ) * β := by
    apply coordinate_truncation_error_bound S v hβ
    intro i hi
    exact (lt_of_not_ge (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).le
  have hSparseU := hSparse S hCard u (truncateCoordinates_supported S v)
  have hUImage : ‖T u‖ ≤ M * ‖v - u‖ + ε := by
    have hEq : T u = T (u - v) + T v := by rw [map_sub]; abel
    apply (congrArg norm hEq).trans_le
    apply (norm_add_le _ _).trans
    apply add_le_add _ hImage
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
      _ ≤ (M + γ) * ‖v - u‖ + ε := by nlinarith [hSparseU.trans hUImage]
      _ ≤ (M + γ) * (Real.sqrt (w : ℝ) * β) + ε :=
        add_le_add (mul_le_mul_of_nonneg_left hError (add_nonneg hM hγ.le)) le_rfl
      _ < γ := hThreshold
  exact (lt_irrefl γ) hContradiction

theorem near_kernel_unit_large_coordinates_explicit {w k : ℕ} (hw : 0 < w) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : EuclideanSpace ℂ (Fin w) →L[ℂ] F) {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    (hSparse : SparseImageLowerBound T k γ) (hT : ‖T‖ ≤ M)
    (v : EuclideanSpace ℂ (Fin w)) (hv : ‖v‖ = 1) (hImage : ‖T v‖ ≤ γ / 2) :
    k ≤ ((Finset.univ : Finset (Fin w)).filter
      (fun i => γ / (4 * Real.sqrt (w : ℝ) * (M + γ)) ≤ ‖v i‖)).card := by
  have hRoot : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hw)
  have hSum : 0 < M + γ := add_pos_of_nonneg_of_pos hM hγ
  apply near_kernel_unit_has_many_large_coordinates T hγ hM (by positivity) hSparse hT ?_ v hv hImage
  have hEq : (M + γ) * (Real.sqrt (w : ℝ) * (γ / (4 * Real.sqrt (w : ℝ) * (M + γ)))) = γ / 4 := by
    field_simp [hRoot.ne', hSum.ne']
    <;> ring
  rw [hEq]
  linarith

end PeriodicBands

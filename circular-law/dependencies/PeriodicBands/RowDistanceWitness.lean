module

public import PeriodicBands.EuclideanRowRestriction
public import PeriodicBands.ProjectionNormalGeometry
public import Mathlib.Analysis.CStarAlgebra.Basic

/-! # A large coordinate of a small-image vector witnesses a small row distance -/

@[expose] public section
noncomputable section
open ContinuousLinearMap Matrix
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def conjugateRowCombination {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin r)) : EuclideanSpace ℂ (Fin n) :=
  ∑ i, star (v i) • WithLp.toLp 2 (A i)

theorem conjugate_row_combination_eq {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin r)) :
    conjugateRowCombination A v = conjugateEuclideanVector (A.toEuclideanLin.adjoint v) := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  ext j
  simp only [conjugateRowCombination, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, PiLp.toLp_apply, smul_eq_mul, conjugateEuclideanVector,
    to_euclidean_lin_apply_entry, map_sum, star_mul, Matrix.conjTranspose_apply, star_star]
  simp only [star_sum, star_mul, star_star]

theorem row_distance_coordinate_witness {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin r)) (i : Fin r)
    (Q : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (hQ : IsStarProjection Q)
    (hRows : ∀ j, i ≠ j → Q (WithLp.toLp 2 (A j)) = WithLp.toLp 2 (A j)) :
    ‖v i‖ * ‖greedyProjectionResidual Q (WithLp.toLp 2 (A i))‖ ≤ ‖A.toEuclideanLin.adjoint v‖ := by
  classical
  let R := 1 - Q
  have hProjection : R (conjugateRowCombination A v) =
      star (v i) • greedyProjectionResidual Q (WithLp.toLp 2 (A i)) := by
    unfold conjugateRowCombination
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_smul]
      rfl
    · intro j _ hji
      rw [map_smul]
      have hFixed := hRows j (Ne.symm hji)
      change star (v j) • (WithLp.toLp 2 (A j) - Q (WithLp.toLp 2 (A j))) = 0
      rw [hFixed, sub_self, smul_zero]
    · simp
  have hNorm : ‖R (conjugateRowCombination A v)‖ ≤ ‖conjugateRowCombination A v‖ := by
    apply (R.le_opNorm _).trans
    have hR : ‖R‖ ≤ 1 := IsStarProjection.norm_le R hQ.one_sub
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  rw [hProjection, norm_smul, norm_star, conjugate_row_combination_eq, conjugateEuclideanVector_norm] at hNorm
  exact hNorm

theorem row_distance_small_of_large_coordinate {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin r)) (i : Fin r)
    (Q : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (hQ : IsStarProjection Q)
    (hRows : ∀ j, i ≠ j → Q (WithLp.toLp 2 (A j)) = WithLp.toLp 2 (A j))
    {β t : ℝ} (hβ : 0 < β) (hLarge : β ≤ ‖v i‖) (hImage : ‖A.toEuclideanLin.adjoint v‖ < β * t) :
    ‖greedyProjectionResidual Q (WithLp.toLp 2 (A i))‖ < t := by
  have h := (mul_le_mul_of_nonneg_right hLarge (norm_nonneg _)).trans
    (row_distance_coordinate_witness A v i Q hQ hRows)
  exact (mul_lt_mul_iff_of_pos_left hβ).mp (h.trans_lt hImage)

end PeriodicBands

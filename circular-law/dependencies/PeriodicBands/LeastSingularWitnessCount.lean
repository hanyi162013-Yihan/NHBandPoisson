module

public import PeriodicBands.LeastSingularVector
public import PeriodicBands.RowDistanceWitness
public import PeriodicBands.OmittedSparseNormal

/-! # A small least singular value has many column-distance witnesses -/

@[expose] public section
noncomputable section
open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
attribute [local instance] Classical.propDecidable

theorem least_singular_many_distance_witnesses {w k : ℕ} (hw : 0 < w)
    (A : Matrix (Fin w) (Fin w) ℂ) {γ M u : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    (hSparse : SparseImageLowerBound A.toEuclideanLin.toContinuousLinearMap k γ) (hNorm : ‖A‖ ≤ M)
    (Q : Fin w → EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w))
    (hQ : ∀ i, IsStarProjection (Q i))
    (hRows : ∀ i j, i ≠ j → Q i (WithLp.toLp 2 (A.conjTranspose j)) = WithLp.toLp 2 (A.conjTranspose j))
    (hSmall : matrixSingularValues A (w - 1) < min (γ / 2) (sparseNormalScale w γ M * u)) :
    k ≤ (Finset.univ.filter (fun i : Fin w =>
      ‖greedyProjectionResidual (Q i) (WithLp.toLp 2 (A.conjTranspose i))‖ < u)).card := by
  obtain ⟨v, hv, hAv⟩ := least_singular_unit_vector hw A
  have hNormMap : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ M := hNorm
  have hCount := near_kernel_unit_large_coordinates_explicit hw A.toEuclideanLin.toContinuousLinearMap
    hγ hM hSparse hNormMap v hv (by
      change ‖A.toEuclideanLin v‖ ≤ γ / 2
      rw [hAv]
      exact (lt_of_lt_of_le hSmall (min_le_left _ _)).le)
  apply hCount.trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiUniv, hiLarge⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨hiUniv, ?_⟩
  apply row_distance_small_of_large_coordinate A.conjTranspose v i (Q i) (hQ i) (hRows i)
    (sparseNormalScale_pos hw hγ hM) hiLarge
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_adjoint, hAv]
  exact lt_of_lt_of_le hSmall (min_le_right _ _)

end PeriodicBands

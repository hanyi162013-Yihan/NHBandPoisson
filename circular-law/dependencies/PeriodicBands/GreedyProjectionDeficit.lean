module

public import PeriodicBands.GreedyProjectionHistory
public import PeriodicBands.ProjectionRangeCoisometry

/-! # The algebraic deficit equals the dimension of the remaining quotient -/

@[expose] public section
noncomputable section
open ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem greedyAcceptedCount_le_dimension {Ω : Type*} {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (n : ℕ) (x : Fin n → Ω) :
    greedyAcceptedCount (greedyRowRejected τ row) n x ≤ k := by
  have hBounds := starProjection_trace_real_bounds (greedyProjectionHistory τ row n x)
    (greedyProjectionHistory_is_projection hτ row n x)
  rw [greedyProjectionHistory_trace hτ row n x, Complex.natCast_re,
    finrank_euclideanSpace_fin] at hBounds
  exact_mod_cast hBounds.2

theorem greedyProjectionHistory_range_finrank {Ω : Type*} {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (n : ℕ) (x : Fin n → Ω) :
    Module.finrank ℂ (greedyProjectionHistory τ row n x).range =
      greedyAcceptedCount (greedyRowRejected τ row) n x := by
  have h := starProjection_trace_eq_range_finrank (greedyProjectionHistory τ row n x)
    (greedyProjectionHistory_is_projection hτ row n x)
  rw [greedyProjectionHistory_trace hτ row n x] at h
  exact_mod_cast h.symm

theorem greedyProjectionHistory_complement_finrank {Ω : Type*} {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (n : ℕ) (x : Fin n → Ω) :
    Module.finrank ℂ (1 - greedyProjectionHistory τ row n x).range =
      greedyDeficitState k (greedyRowRejected τ row) n x := by
  have h := starProjection_trace_eq_range_finrank (1 - greedyProjectionHistory τ row n x)
    (greedyProjectionHistory_is_projection hτ row n x).one_sub
  change (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin k)))
    (1 - (greedyProjectionHistory τ row n x).toLinearMap) = _ at h
  rw [map_sub, LinearMap.trace_one, finrank_euclideanSpace_fin,
    greedyProjectionHistory_trace hτ row n x, ← Nat.cast_sub (greedyAcceptedCount_le_dimension hτ row n x)] at h
  rw [greedyDeficitState_eq_sub_accepted]
  exact_mod_cast h.symm

theorem greedyProjectionHistory_full_iff_deficit_zero {Ω : Type*} {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin k)) (n : ℕ) (x : Fin n → Ω) :
    greedyProjectionHistory τ row n x = 1 ↔ greedyDeficitState k (greedyRowRejected τ row) n x = 0 := by
  constructor
  · intro hFull
    have hTrace := greedyProjectionHistory_trace hτ row n x
    rw [hFull] at hTrace
    simp only [ContinuousLinearMap.toLinearMap_one, LinearMap.trace_one,
      finrank_euclideanSpace_fin] at hTrace
    have hCount : k = greedyAcceptedCount (greedyRowRejected τ row) n x := by exact_mod_cast hTrace
    rw [greedyDeficitState_eq_sub_accepted]
    exact Nat.sub_eq_zero_iff_le.mpr hCount.le
  · intro hZero
    have hCount : greedyAcceptedCount (greedyRowRejected τ row) n x = k := by
      rw [greedyDeficitState_eq_sub_accepted] at hZero
      exact le_antisymm (greedyAcceptedCount_le_dimension hτ row n x) (Nat.sub_eq_zero_iff_le.mp hZero)
    apply starProjection_eq_one_of_full_trace _ (greedyProjectionHistory_is_projection hτ row n x)
    rw [greedyProjectionHistory_trace hτ row n x, hCount, finrank_euclideanSpace_fin]

end PeriodicBands

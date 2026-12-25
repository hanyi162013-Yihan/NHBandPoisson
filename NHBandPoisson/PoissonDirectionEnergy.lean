module

public import NHBandPoisson.PoissonDirectionBasis

/-! The homogeneous row shift excludes the pin when it lies in the block.
Its Rayleigh quotient is bounded by the full central-block energy appearing
in (6.5). -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}

variable {m : ℕ} {p : Fin (m+1)} {a : Fin n} {i : Site W n}


namespace DirectionRows

theorem center_bound (R : DirectionRows i a p) (u : RevisedCoreIndex W a → ℂ) :
    directionTotal (fun j ↦ u (R.center j)) ≤
      ∑ y : Fin W, ‖u (directionCenter a y)‖^2 := by
  let e : RowOffPin p ↪ Fin W := ⟨R.row,R.row_injective⟩
  let g y := ‖u (directionCenter a y)‖^2
  have h : (∑ y ∈ Finset.univ.map e,g y) ≤ ∑ y,g y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ ↦ sq_nonneg _)
  rw [Finset.sum_map] at h
  exact h

theorem frame (R : DirectionRows i a p) (w : ℂ)
    (B : Matrix (RevisedCoreIndex W a) (Fin (m+1)) ℂ) (hi : Function.Injective B.mulVec) :
    ∃ (V : Matrix (RevisedCoreIndex W a) (Fin (m+1)) ℂ) (b : Fin (m+1) → ℝ),
      Vᴴ * V = 1 ∧ (∀ j,0 ≤ b j) ∧ DirectionSpectrum W (R.shift w V) b ∧
      (∀ v, directionAverage b v ≤ directionEnergy w (WithLp.toLp 2 (V *ᵥ v))) ∧
      ∀ u, ∃ v, B *ᵥ u = V *ᵥ v := by
  obtain ⟨V,s,hV,hs,hc,h⟩ := direction_frame_exists B hi R.center
  let b j := 3*‖w‖^2*s j
  have hb (v : Fin (m+1) → ℂ) :
      (∑ j, b j * ‖v j‖^2) =
        3*‖w‖^2*directionTotal (fun j ↦ (V *ᵥ v) (R.center j)) := by
    rw [hc,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  refine ⟨V,b,hV,fun j ↦ mul_nonneg (by positivity) (hs j),?_,?_,h⟩
  · intro v
    rw [R.shift_total,hb]
    ring
  · intro v
    rw [directionAverage,hb,directionEnergy,EuclideanSpace.norm_sq_eq]
    change _ ≤ 3*‖w‖^2*(∑ y : Fin W, ‖(V *ᵥ v) (directionCenter a y)‖^2) /
      directionTotal (V *ᵥ v)
    rw [directionTotal_frame V hV]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (R.center_bound _) (by positivity))
      (by unfold directionTotal; positivity)

end DirectionRows

end NHBandPoisson


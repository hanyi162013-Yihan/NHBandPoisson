module

public import PeriodicBands.CoarseOutsideMatrix
public import PeriodicBands.OriginalShiftedEnergy

/-! # Original finite-variance outside entries instantiate the coarse energy budget -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def coarseBlockIndexEquivFin (w r : ℕ) : CoarseBlockIndex w r ≃ Fin (r * w) :=
  (Fintype.equivFin _).trans (finCongr (coarseBlockIndex_card w r))

theorem matrix_entry_energy_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix κ κ ℂ) :
    (∑ i, ∑ j, ‖A (e i) (e j)‖ ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  calc
    _ = ∑ i : ι, ∑ j : κ, ‖A (e i) j‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (fun j => ‖A (e i) j‖ ^ 2)
    _ = _ := e.sum_comp (fun i => ∑ j, ‖A i j‖ ^ 2)

def originalCoarseOutside (w r : ℕ) (θ : Fin (r * w) → Fin (r * w) → ℝ)
    (D : Matrix (Fin (r * w)) (Fin (r * w)) ℂ) (x : Fin (r * w) → Fin (r * w) → ℝ) :
    CoarseBlockOutsideData w r :=
  coarseOutsideDataOfMatrix w r ((originalRectangularNoise θ x + D).submatrix
    (coarseBlockIndexEquivFin w r) (coarseBlockIndexEquivFin w r))

theorem originalCoarseOutside_measurable (w r : ℕ) (θ : Fin (r * w) → Fin (r * w) → ℝ)
    (D : Matrix (Fin (r * w)) (Fin (r * w)) ℂ) :
    Measurable (originalCoarseOutside w r θ D) := by
  have hNoise : Continuous (fun x => originalRectangularNoise θ x + D) := by
    unfold originalRectangularNoise
    fun_prop
  exact (coarseOutsideDataOfMatrix_measurable w r).comp
    ((matrix_submatrix_measurable _ _).comp hNoise.measurable)

theorem originalCoarseOutside_energy (w r : ℕ) (θ : Fin (r * w) → Fin (r * w) → ℝ)
    (D : Matrix (Fin (r * w)) (Fin (r * w)) ℂ) (x : Fin (r * w) → Fin (r * w) → ℝ) :
    coarseOutsideEnergy w r (originalCoarseOutside w r θ D x) =
      ∑ i, ∑ j, ‖(originalRectangularNoise θ x + D) i j‖ ^ 2 := by
  rw [originalCoarseOutside, coarseOutsideDataOfMatrix_energy]
  simpa only [Matrix.submatrix_apply] using
    matrix_entry_energy_equiv (coarseBlockIndexEquivFin w r) (originalRectangularNoise θ x + D)

theorem original_coarse_outside_energy_integrable (w r : ℕ)
    (laws : Fin (r * w) → Fin (r * w) → RealEntryLaw)
    (θ : Fin (r * w) → Fin (r * w) → ℝ) (D : Matrix (Fin (r * w)) (Fin (r * w)) ℂ) :
    Integrable (fun x => coarseOutsideEnergy w r (originalCoarseOutside w r θ D x))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  simp only [originalCoarseOutside_energy]
  exact original_shifted_energy_integrable laws θ D

theorem original_coarse_outside_energy_expectation {w r : ℕ} (hw : 0 < w) (hr : 0 < r)
    (laws : Fin (r * w) → Fin (r * w) → RealEntryLaw)
    (θ : Fin (r * w) → Fin (r * w) → ℝ) (D : Matrix (Fin (r * w)) (Fin (r * w)) ℂ)
    {B C : ℝ} (hθ : ∀ i j, θ i j ^ 2 ≤ B) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, coarseOutsideEnergy w r (originalCoarseOutside w r θ D x)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ≤
        (2 * r * (B + C ^ 2)) * w := by
  simp only [originalCoarseOutside_energy]
  have h := original_shifted_energy_expectation_bound (Nat.mul_pos hr hw) laws θ D hθ hC hD
  apply h.trans_eq
  push_cast
  ring

theorem original_coarse_outside_energy_of_total_variance {w r : ℕ}
    (laws : Fin (r * w) → Fin (r * w) → RealEntryLaw)
    (θ : Fin (r * w) → Fin (r * w) → ℝ) (D : Matrix (Fin (r * w)) (Fin (r * w)) ℂ)
    {B C : ℝ} (hVariance : (∑ i, ∑ j, θ i j ^ 2 / (r * w : ℕ)) ≤ B * (r * w : ℕ))
    (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, coarseOutsideEnergy w r (originalCoarseOutside w r θ D x)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ≤
        (2 * r * (B + C ^ 2)) * w := by
  simp only [originalCoarseOutside_energy]
  apply (original_shifted_energy_expectation_of_total_variance laws θ D hVariance hC hD).trans_eq
  push_cast
  ring

end PeriodicBands

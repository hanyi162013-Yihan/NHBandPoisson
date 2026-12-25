module

public import PeriodicBands.PhysicalPastHistory
public import PeriodicBands.LargeRowMinorScaling

/-! # Concrete measurable good past events for the last-row scalar estimate -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def GoodPhysicalPast {w : ℕ} (δ L : ℝ) (θ : ℕ → Fin w → ℝ)
    (D : Matrix (Fin w) (Fin w) ℂ) (n : ℕ) : Set (Fin n → Fin w → ℝ) :=
  {x | (∀ c : Fin (sparseMinorDimension w) ↪o Fin w,
      HasLargeRowMinor (δ / ((sparseMinorDimension w : ℝ) * Real.sqrt w))
        ((paddedHistoryMatrix (fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m)) n x).submatrix id c)) ∧
    (∑ i, ∑ j, ‖physicalPastNoise n θ x i j‖ ^ 2) ≤ L * w}

theorem goodPhysicalPast_measurableSet {w : ℕ} (δ L : ℝ) (θ : ℕ → Fin w → ℝ)
    (D : Matrix (Fin w) (Fin w) ℂ) (n : ℕ) : MeasurableSet (GoodPhysicalPast δ L θ D n) := by
  classical
  haveI : Fintype (Fin (sparseMinorDimension w) ↪o Fin w) := Fintype.ofFinite _
  have hA := paddedHistoryMatrix_measurable
    (fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m))
    (fun m => (physicalOriginalRow_continuous _ _ _).measurable) n
  have hMinor : MeasurableSet {x : Fin n → Fin w → ℝ | ∀ c : Fin (sparseMinorDimension w) ↪o Fin w,
      HasLargeRowMinor (δ / ((sparseMinorDimension w : ℝ) * Real.sqrt w))
        ((paddedHistoryMatrix (fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m)) n x).submatrix id c)} := by
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro c
    have hSub : Measurable (fun x : Fin n → Fin w → ℝ =>
        (paddedHistoryMatrix (fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m)) n x).submatrix id c) := by
      apply measurable_pi_lambda
      intro i
      apply measurable_pi_lambda
      intro j
      exact (measurable_pi_apply (c j)).comp ((measurable_pi_apply i).comp hA)
    exact (hasLargeRowMinor_measurableSet _).preimage hSub
  have hEnergy : Measurable (fun x : Fin n → Fin w → ℝ => ∑ i, ∑ j, ‖physicalPastNoise n θ x i j‖ ^ 2) := by
    have hNoise := physicalPastNoise_continuous n θ
    fun_prop
  exact hMinor.inter (measurableSet_le hEnergy measurable_const)

theorem goodPhysicalPast_large_normal {w n : ℕ} (hw : 0 < w) (hn : n < w)
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (θ : ℕ → Fin w → ℝ)
    (D : Matrix (Fin w) (Fin w) ℂ) (x : Fin n → Fin w → ℝ)
    (hx : x ∈ GoodPhysicalPast δ L θ D n) :
    LargeCoordinateNormal
      (1 - chronologicalProjection (fun m => physicalOriginalRow (w : ℝ) (θ m) (matrixRowSequence D m)) n x)
      (pastNormalThreshold δ L D) (sparseMinorDimension w) := by
  exact good_past_history_has_large_normal hw hn hδ hL _ x (physicalPastNoise n θ x) D
    (padded_physical_history_eq_noise_add_deformation hw θ D x) hx.1 hx.2

end PeriodicBands

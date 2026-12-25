module

public import PeriodicBands.ComplexFlatProfileAnnealed
public import PeriodicBands.ComplexProfilePermanentMoment
public import PeriodicBands.UniformStochasticPermanentCalibration

/-! # Circular annealed calibration for complex laws and arbitrary diverging matrix dimensions -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem complex_flat_profile_annealed_eq_permanent_pressure {M : ℕ}
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) :
    complexFlatProfileAnnealedLogDet laws S z / M = permanentPressure S (fun _ => 0) z := by
  rw [complex_flat_profile_annealed_eq]
  exact complex_profile_annealed_eq_permanent_pressure _ S hS z

theorem uniform_stochastic_permanent_calibration_any_size (R : ℝ) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ M : ℕ, 0 < M →
      ∀ S : Matrix (Fin M) (Fin M) ℝ, (∀ i j, 0 ≤ S i j) →
      (∀ i, (∑ j, S i j) = 1) → (∀ j, (∑ i, S i j) = 1) →
      (∀ i j, S i j ≤ η) →
      (∫ z in Metric.closedBall (0 : ℂ) R,
        |permanentPressure S (fun _ => 0) z - horizontalEllipticPotential 0 z|) < δ := by
  intro δ hδ
  obtain ⟨η, hη, hBound⟩ := uniform_stochastic_permanent_circular_calibration R δ hδ
  refine ⟨η, hη, ?_⟩
  intro M hM S hS hRow hCol hEntry
  cases M with
  | zero => omega
  | succ N => exact hBound N ⟨S, hS, hRow, hCol⟩ hEntry

theorem complex_family_annealed_circular_calibration_any_size
    (P : IndependentProfileSequence) {F : Type*} (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F) (R : ℝ) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      |complexFlatProfileAnnealedLogDet (fun p => laws (tags n p)) (P.S n) z / P.size n -
        horizontalEllipticPotential 0 z|) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨η, hη, hBound⟩ := uniform_stochastic_permanent_calibration_any_size R δ hδ
  filter_upwards [P.vanishing.eventually (eventually_lt_nhds hη)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  simp_rw [complex_flat_profile_annealed_eq_permanent_pressure _ _ (P.nonneg n)]
  exact hBound (P.size n) (P.positive n) (P.S n) (P.nonneg n) (P.row_sum n) (P.col_sum n)
    (fun i j => (P.entry_le n i j).trans hn.le)

end PeriodicBands

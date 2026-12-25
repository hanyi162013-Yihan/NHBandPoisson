module

public import PeriodicBands.UniformReferenceAnalyticLimit
public import PeriodicBands.OriginalProfileEnergyBounds
public import PeriodicBands.CircularRegularizedBranch
public import EllipticLaw.Appendix.ExpectedPotentialFromHeightTrace

/-! # The actual expected regularized logarithm of the independent reference

Integration of the proved height-trace limit, with the uniform normalization
at infinite height, identifies the explicit potential. Dimensions are arbitrary.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem uniform_reference_expected_potential_tendsto (P : IndependentProfileSequence) (z : ℂ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => ∫ x, regularizedLogDet
      (varianceProfileMatrix (P.S n) (Matrix.scalar (Fin (P.size n)) z) x) η
      ∂originalFlatEntryMeasure (fun _ => uniformRealEntryLaw)) atTop
      (nhds (circularRegularizedPotential z η)) := by
  let μ := fun n => originalFlatEntryMeasure (ι := Fin (P.size n)) (fun _ => uniformRealEntryLaw)
  let X := fun n => varianceProfileMatrix (P.S n) (Matrix.scalar (Fin (P.size n)) z)
  let F := fun n => expectedRegularizedPotential (μ n) (X n)
  let f := fun n => expectedRegularizedHeightTrace (μ n) (X n)
  have hMeas (n : ℕ) : Measurable (X n) := varianceProfileMatrix_measurable _ _
  have hEnergy (n : ℕ) : Integrable (fun x => matrixFrobeniusSq (X n x)) (μ n) :=
    original_profile_energy_integrable _ _ _
  have hDer (n : ℕ) (t : ℝ) (ht : 0 < t) : HasDerivAt (F n) (f n t) t := by
    haveI := P.nonempty n
    exact hasDerivAt_expectedRegularizedPotential (μ n) (X n) (hMeas n) (hEnergy n) ht
  have hCont (n : ℕ) : ContinuousOn (f n) (Set.Ioi (0 : ℝ)) := by
    haveI := P.nonempty n
    exact expectedRegularizedHeightTrace_continuousOn (μ n) (X n) (hMeas n)
  have hBound (n : ℕ) (t : ℝ) (ht : 0 < t) : 0 ≤ f n t ∧ f n t ≤ 1 / t := by
    haveI := P.nonempty n
    exact expectedRegularizedHeightTrace_bounds (μ n) (X n) (hMeas n) ht
  have hNorm (n : ℕ) (t : ℝ) (ht : 0 < t) :
      0 ≤ F n t - Real.log t ∧ F n t - Real.log t ≤ (1 + ‖z‖ ^ 2) / t ^ 2 := by
    haveI := P.nonempty n
    have h := expectedRegularizedPotential_height_error (μ n) (X n) (hMeas n) (hEnergy n) ht
    refine ⟨h.1, h.2.trans ?_⟩
    have hN : (0 : ℝ) < P.size n := by exact_mod_cast P.positive n
    have hDiv := div_le_div_of_nonneg_right
      (independent_profile_shift_energy_bound P n (fun _ => uniformRealEntryLaw) z)
      (by positivity : 0 ≤ 2 * (P.size n : ℝ) * t ^ 2)
    simp only [Fintype.card_fin]
    convert! hDiv using 1
    field_simp
    <;> ring
  have hLim := height_potential_convergence_of_trace_limit F f
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) z hDer hCont hBound (1 + ‖z‖ ^ 2) hNorm
    (fun t ht => uniform_reference_height_trace_tendsto P z ht) hη
  rw [← circularRegularizedPotential_eq_dyson z hη] at hLim
  exact hLim

end PeriodicBands

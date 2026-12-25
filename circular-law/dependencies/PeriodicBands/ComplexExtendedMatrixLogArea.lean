module

public import PeriodicBands.ExtendedMatrixLogArea
public import PeriodicBands.ComplexFlatEntryMoments

/-! # Discharge C.11's extended square-log hypothesis for actual original matrices

The determinant is monic in the planar parameter for every realization. Thus
every singular value is positive almost everywhere in probability times area,
even if the scalar entry laws have atoms. Extended losses agree with the real
losses there, and the planar square bound needs only expected Frobenius energy.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem complex_extended_singular_log_planar_square_bound
    {M : ℕ} (hM : 0 < M) (laws : Fin M × Fin M → CenteredUnitLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (s : Set ℂ) (hs : volume s ≠ ⊤) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    (∫⁻ p : (Fin M × Fin M → ℂ) × ℂ, extendedEmpiricalNegativeLog M
      (fun j => matrixSingularValues (Matrix.scalar (Fin M) p.2 - complexVarianceProfileMatrix S 0 p.1) (M - j - 1)) ^ 2
      ∂(complexFlatEntryMeasure laws).prod (volume.restrict s)) ≤
      ENNReal.ofReal (4 * (∫ z in s, ‖z‖ ^ 2) + volume.real s *
        (4 * (∑ i, ∑ j, S i j) / M) + 4 * Real.pi) := by
  have h := random_extended_singular_log_planar_square_bound (complexFlatEntryMeasure laws) hM
    (complexVarianceProfileMatrix S 0) (complexVarianceProfileMatrix_measurable S 0)
    (complex_profile_energy_integrable laws S 0) s hs hz2
  rw [complex_profile_noise_energy_mean laws S hS] at h
  exact h

end PeriodicBands

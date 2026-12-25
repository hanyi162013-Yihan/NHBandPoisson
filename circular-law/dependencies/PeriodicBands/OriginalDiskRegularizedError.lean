module

public import PeriodicBands.CompactRegularizedError

/-! # Original-law integrability and finite-mesh bounds for the actual disk maximum -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_regularizedErrorAt_integrable (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun x => regularizedErrorAt (varianceProfileMatrix S 0 x) z η) (originalFlatEntryMeasure laws) := by
  have h := integrable_regularizedLogDet (originalFlatEntryMeasure laws)
    (varianceProfileMatrix S (Matrix.scalar ι (-z))) (varianceProfileMatrix_measurable _ _)
    (original_profile_energy_integrable _ _ _) hη
  have hAbs : Integrable (fun x => |regularizedLogDet (varianceProfileMatrix S (Matrix.scalar ι (-z)) x) η -
      circularRegularizedPotential z η|) (originalFlatEntryMeasure laws) := (h.sub (integrable_const _)).abs
  simpa only [varianceProfileMatrix_negative_shift, regularizedErrorAt] using! hAbs

theorem original_diskRegularizedError_integrable (P : IndependentProfileSequence)
    (laws : ι × ι → RealEntryLaw) (S : Matrix ι ι ℝ) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    Integrable (fun x => diskRegularizedError (varianceProfileMatrix S 0 x) R η) (originalFlatEntryMeasure laws) := by
  have hMajor : Integrable (fun x => regularizedErrorAt (varianceProfileMatrix S 0 x) 0 η + R / η)
      (originalFlatEntryMeasure laws) := (original_regularizedErrorAt_integrable laws S 0 hη).add (integrable_const _)
  have hMeas := (diskRegularizedError_continuous P R hη).measurable.comp (varianceProfileMatrix_measurable S 0)
  exact hMajor.mono_nonneg hMeas.aestronglyMeasurable
    (ae_of_all _ (fun x => diskRegularizedError_nonneg P _ hR hη))
    (ae_of_all _ (fun x => diskRegularizedError_coarse_bound P _ hR hη))

theorem original_diskRegularizedError_mesh_bound (P : IndependentProfileSequence)
    (laws : ι × ι → RealEntryLaw) (S : Matrix ι ι ℝ) {R η δ : ℝ}
    (hR : 0 ≤ R) (hη : 0 < η) (t : Finset ℂ)
    (hCover : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ∃ w ∈ t, ‖z - w‖ < δ) :
    (∫ x, diskRegularizedError (varianceProfileMatrix S 0 x) R η ∂originalFlatEntryMeasure laws) ≤
      (∑ w ∈ t, ∫ x, regularizedErrorAt (varianceProfileMatrix S 0 x) w η ∂originalFlatEntryMeasure laws) + δ / η := by
  have hEach (x : ι × ι → ℝ) : diskRegularizedError (varianceProfileMatrix S 0 x) R η ≤
      (∑ w ∈ t, regularizedErrorAt (varianceProfileMatrix S 0 x) w η) + δ / η := by
    apply diskRegularizedError_le P _ hR hη
    intro z hz
    obtain ⟨w, hw, hzw⟩ := hCover z hz
    have hPoint := regularizedErrorAt_spatial_bound P (varianceProfileMatrix S 0 x) z w hη
    have hOne : regularizedErrorAt (varianceProfileMatrix S 0 x) w η ≤
        ∑ v ∈ t, regularizedErrorAt (varianceProfileMatrix S 0 x) v η :=
      Finset.single_le_sum (f := fun v => regularizedErrorAt (varianceProfileMatrix S 0 x) v η)
        (fun v _ => abs_nonneg _) hw
    have hSmall := div_le_div_of_nonneg_right hzw.le hη.le
    linarith
  have hSum : Integrable (fun x => ∑ w ∈ t, regularizedErrorAt (varianceProfileMatrix S 0 x) w η)
      (originalFlatEntryMeasure laws) := integrable_finsetSum t (fun w _ => original_regularizedErrorAt_integrable laws S w hη)
  have hMajor : Integrable (fun x => (∑ w ∈ t, regularizedErrorAt (varianceProfileMatrix S 0 x) w η) + δ / η)
      (originalFlatEntryMeasure laws) := hSum.add (integrable_const _)
  have h := integral_mono (original_diskRegularizedError_integrable P laws S hR hη) hMajor hEach
  rw [integral_add hSum (integrable_const _),
    integral_finsetSum t (fun w _ => original_regularizedErrorAt_integrable laws S w hη),
    integral_const, probReal_univ, one_smul] at h
  exact h

end PeriodicBands

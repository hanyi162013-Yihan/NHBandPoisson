module

public import PeriodicBands.RegularizedSpatialLipschitz
public import Mathlib.Topology.Order.Compact

/-! # A measurable actual maximum of the regularized-log error on a fixed disk -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped NNReal Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def regularizedErrorAt (A : Matrix ι ι ℂ) (z : ℂ) (η : ℝ) : ℝ :=
  |regularizedLogDet (A - Matrix.scalar ι z) η - circularRegularizedPotential z η|

def diskRegularizedError (A : Matrix ι ι ℂ) (R η : ℝ) : ℝ :=
  sSup ((fun z => regularizedErrorAt A z η) '' Metric.closedBall (0 : ℂ) R)

theorem circularRegularizedPotential_continuous (P : IndependentProfileSequence) {η : ℝ} (hη : 0 < η) :
    Continuous (fun z => circularRegularizedPotential z η) := by
  have hLip : LipschitzWith (⟨1 / (2 * η), by positivity⟩ : ℝ≥0) (fun z => circularRegularizedPotential z η) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.dist_eq, dist_eq_norm]
    change _ ≤ (1 / (2 * η)) * ‖z - w‖
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using! circularRegularizedPotential_spatial_lipschitz P z w hη
  exact hLip.continuous

theorem scalar_matrix_continuous : Continuous (fun z : ℂ => Matrix.scalar ι z) := by
  have he : (fun z : ℂ => Matrix.scalar ι z) = (fun z : ℂ => z • (1 : Matrix ι ι ℂ)) := by
    funext z
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, hij]
  rw [he]
  exact continuous_id.smul continuous_const

theorem regularizedErrorAt_joint_continuous (P : IndependentProfileSequence) {η : ℝ} (hη : 0 < η) :
    Continuous (fun p : Matrix ι ι ℂ × ℂ => regularizedErrorAt p.1 p.2 η) := by
  have hShift : Continuous (fun p : Matrix ι ι ℂ × ℂ => p.1 - Matrix.scalar ι p.2) :=
    continuous_fst.sub (scalar_matrix_continuous.comp continuous_snd)
  exact (((contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.comp hShift).sub
    ((circularRegularizedPotential_continuous P hη).comp continuous_snd)).abs

theorem diskRegularizedError_continuous (P : IndependentProfileSequence) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    Continuous (fun A : Matrix ι ι ℂ => diskRegularizedError A R η) :=
  (isCompact_closedBall (0 : ℂ) R).continuous_sSup (regularizedErrorAt_joint_continuous (ι := ι) P hη)

theorem diskRegularizedError_attained (P : IndependentProfileSequence) (A : Matrix ι ι ℂ)
    {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) R, diskRegularizedError A R η = regularizedErrorAt A z η := by
  have hNonempty : (Metric.closedBall (0 : ℂ) R).Nonempty :=
    ⟨0, by simpa only [Metric.mem_closedBall, dist_self] using hR⟩
  have hInsert : Continuous (fun z : ℂ => (A, z)) := continuous_const.prodMk continuous_id
  have hc : Continuous (fun z : ℂ => regularizedErrorAt A z η) := by
    simpa only [Function.comp_def] using!
      (regularizedErrorAt_joint_continuous (ι := ι) P hη).comp hInsert
  have h : ∃ z ∈ Metric.closedBall (0 : ℂ) R,
      sSup ((fun z => regularizedErrorAt A z η) '' Metric.closedBall (0 : ℂ) R) = regularizedErrorAt A z η :=
    (isCompact_closedBall (0 : ℂ) R).exists_sSup_image_eq
      (f := fun z : ℂ => regularizedErrorAt A z η) hNonempty hc.continuousOn
  exact h

theorem diskRegularizedError_nonneg (P : IndependentProfileSequence) (A : Matrix ι ι ℂ)
    {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) : 0 ≤ diskRegularizedError A R η := by
  obtain ⟨z, hz, he⟩ := diskRegularizedError_attained P A hR hη
  rw [he]
  exact abs_nonneg _

theorem diskRegularizedError_le (P : IndependentProfileSequence) (A : Matrix ι ι ℂ)
    {R η B : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hBound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, regularizedErrorAt A z η ≤ B) :
    diskRegularizedError A R η ≤ B := by
  obtain ⟨z, hz, he⟩ := diskRegularizedError_attained P A hR hη
  rw [he]
  exact hBound z hz

theorem regularizedErrorAt_spatial_bound (P : IndependentProfileSequence)
    (A : Matrix ι ι ℂ) (z w : ℂ) {η : ℝ} (hη : 0 < η) :
    regularizedErrorAt A z η ≤ regularizedErrorAt A w η + ‖z - w‖ / η := by
  have h := (abs_le.mp (regularized_spatial_error_lipschitz P A z w hη)).2
  change regularizedErrorAt A z η - regularizedErrorAt A w η ≤ _ at h
  linarith

theorem diskRegularizedError_coarse_bound (P : IndependentProfileSequence) (A : Matrix ι ι ℂ)
    {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    diskRegularizedError A R η ≤ regularizedErrorAt A 0 η + R / η := by
  apply diskRegularizedError_le P A hR hη
  intro z hz
  have hn : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using! hz
  have h := regularizedErrorAt_spatial_bound P A z 0 hη
  simp only [sub_zero] at h
  exact h.trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right hn hη.le))

end PeriodicBands

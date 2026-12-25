module

public import PeriodicBands.OriginalRegularizationGapArea
public import PeriodicBands.OriginalUniformRegularizationLimit

/-! # Expected area error from negative singular-log tails and fixed regularization -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

def circularPotentialErrorAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) : ℝ :=
  |normalizedLogDet A z - horizontalEllipticPotential 0 z|

theorem circularPotentialErrorAt_joint_measurable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] (X : Ω → Matrix ι ι ℂ) (hX : Measurable X) :
    Measurable (fun p : Ω × ℂ => circularPotentialErrorAt (X p.1) p.2) :=
  ((normalizedLogDet_random_joint_measurable hX).sub
    ((horizontalEllipticPotential_measurable (by norm_num) (by norm_num)).comp measurable_snd)).abs

theorem regularizedErrorAt_le_disk {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : IndependentProfileSequence) (A : Matrix ι ι ℂ) {R η : ℝ} (hη : 0 < η)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    regularizedErrorAt A z η ≤ diskRegularizedError A R η := by
  have hInsert : Continuous (fun z : ℂ => (A, z)) := continuous_const.prodMk continuous_id
  have hc : Continuous (fun z : ℂ => regularizedErrorAt A z η) := by
    simpa only [Function.comp_def] using!
      (regularizedErrorAt_joint_continuous (ι := ι) P hη).comp hInsert
  exact le_csSup ((isCompact_closedBall (0 : ℂ) R).image hc).bddAbove
    (Set.mem_image_of_mem _ hz)

theorem circularPotentialErrorAt_regularized_bound {M : ℕ} (hM : 0 < M)
    (P : IndependentProfileSequence) (A : Matrix (Fin M) (Fin M) ℂ)
    {R η : ℝ} (hη : 0 < η) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R)
    (hGap : 0 ≤ regularizedLogDet (A - Matrix.scalar (Fin M) z) η - normalizedLogDet A z) :
    circularPotentialErrorAt A z ≤
      regularizedLogDet (A - Matrix.scalar (Fin M) z) η - normalizedLogDet A z +
        diskRegularizedError A R η + η := by
  haveI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hF := circularRegularizedPotential_height_error z hη
  rw [← horizontal_circular_potential_eq z] at hF
  have hFirst := abs_sub_le (normalizedLogDet A z)
    (regularizedLogDet (A - Matrix.scalar (Fin M) z) η) (horizontalEllipticPotential 0 z)
  have hSecond := abs_sub_le (regularizedLogDet (A - Matrix.scalar (Fin M) z) η)
    (circularRegularizedPotential z η) (horizontalEllipticPotential 0 z)
  have hAbs : |normalizedLogDet A z - regularizedLogDet (A - Matrix.scalar (Fin M) z) η| =
      regularizedLogDet (A - Matrix.scalar (Fin M) z) η - normalizedLogDet A z := by
    rw [abs_sub_comm, abs_of_nonneg hGap]
  rw [hAbs] at hFirst
  rw [abs_of_nonneg hF.1] at hSecond
  have hDisk := regularizedErrorAt_le_disk P A hη hz
  dsimp only [regularizedErrorAt, circularPotentialErrorAt] at *
  linarith

theorem original_circularPotentialError_area_bound {M : ℕ} (hM : 0 < M)
    (P : IndependentProfileSequence) (laws : Fin M × Fin M → RealEntryLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {V : ℝ} (hTotal : (∑ i, ∑ j, S i j) ≤ V * M)
    {s : Set ℂ} (hsMeas : MeasurableSet s) (hs : volume s ≠ ⊤)
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {R : ℝ} (hR : 0 ≤ R) (hContain : s ⊆ Metric.closedBall (0 : ℂ) R)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1) (hCut : δ ≤ Real.exp (-1)) :
    let μ := (originalFlatEntryMeasure laws).prod (volume.restrict s)
    Integrable (fun p : (Fin M × Fin M → ℝ) × ℂ => circularPotentialErrorAt (varianceProfileMatrix S 0 p.1) p.2) μ ∧
      (∫ p : (Fin M × Fin M → ℝ) × ℂ, circularPotentialErrorAt (varianceProfileMatrix S 0 p.1) p.2 ∂μ) ≤
        2 * (∫ p, empiricalNegativeLogTail M δ
          (fun j => matrixSingularValues (varianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) (M - j - 1)) ∂μ) +
        volume.real s * (η ^ 2 / (2 * δ ^ 2)) +
        volume.real s * (∫ x, diskRegularizedError (varianceProfileMatrix S 0 x) R η ∂originalFlatEntryMeasure laws) +
        volume.real s * η := by
  intro μ
  haveI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let gap := fun p : (Fin M × Fin M → ℝ) × ℂ =>
    regularizedLogDet (varianceProfileMatrix S 0 p.1 - Matrix.scalar (Fin M) p.2) η -
      normalizedLogDet (varianceProfileMatrix S 0 p.1) p.2
  have hGap := original_regularization_gap_area_bound hM laws S hS hTotal s hs hz2 hδ hη hη1 hCut
  have hGapInt : Integrable gap μ := hGap.1
  have hDiskInt := original_diskRegularizedError_integrable P laws S hR hη
  have hDiskProd : Integrable (fun p : (Fin M × Fin M → ℝ) × ℂ =>
      diskRegularizedError (varianceProfileMatrix S 0 p.1) R η) μ := hDiskInt.comp_fst _
  have hMajor : Integrable (fun p : (Fin M × Fin M → ℝ) × ℂ =>
      gap p + diskRegularizedError (varianceProfileMatrix S 0 p.1) R η + η) μ :=
    (hGapInt.add hDiskProd).add (integrable_const _)
  have hX := varianceProfileMatrix_measurable S (0 : Matrix (Fin M) (Fin M) ℂ)
  have hAe := random_planar_characteristic_ne_zero (originalFlatEntryMeasure laws) hM (varianceProfileMatrix S 0) hX s
  have hMem : ∀ᵐ p : (Fin M × Fin M → ℝ) × ℂ ∂μ, p.2 ∈ s := by
    exact (Measure.quasiMeasurePreserving_snd (μ := originalFlatEntryMeasure laws)
      (ν := volume.restrict s)).ae (ae_restrict_mem hsMeas)
  have hBound : ∀ᵐ p : (Fin M × Fin M → ℝ) × ℂ ∂μ,
      circularPotentialErrorAt (varianceProfileMatrix S 0 p.1) p.2 ≤
        gap p + diskRegularizedError (varianceProfileMatrix S 0 p.1) R η + η := by
    filter_upwards [hAe, hMem] with p hp hps
    exact circularPotentialErrorAt_regularized_bound hM P _ hη (hContain hps)
      (characteristic_regularization_gap_tail_bound hM _ p.2 hp hδ hη hη1 hCut).1
  have hInt := hMajor.mono_nonneg
    (circularPotentialErrorAt_joint_measurable _ hX).aestronglyMeasurable
    (ae_of_all _ (fun _ => abs_nonneg _)) hBound
  refine ⟨hInt, ?_⟩
  have h := integral_mono_ae hInt hMajor hBound
  have hSumInt : Integrable (fun p : (Fin M × Fin M → ℝ) × ℂ =>
      gap p + diskRegularizedError (varianceProfileMatrix S 0 p.1) R η) μ := hGapInt.add hDiskProd
  rw [integral_add hSumInt (integrable_const _), integral_add hGapInt hDiskProd] at h
  change (∫ p : (Fin M × Fin M → ℝ) × ℂ, circularPotentialErrorAt (varianceProfileMatrix S 0 p.1) p.2 ∂μ) ≤
    (∫ p, gap p ∂μ) +
      (∫ p : (Fin M × Fin M → ℝ) × ℂ, diskRegularizedError (varianceProfileMatrix S 0 p.1) R η
        ∂(originalFlatEntryMeasure laws).prod (volume.restrict s)) + (∫ p, η ∂μ) at h
  rw [integral_fun_fst (fun x => diskRegularizedError (varianceProfileMatrix S 0 x) R η),
    integral_const, smul_eq_mul, smul_eq_mul] at h
  have hMass : μ.real Set.univ = volume.real s := by
    have h := measureReal_prod_prod (μ := originalFlatEntryMeasure laws) (ν := volume.restrict s)
      (Set.univ : Set (Fin M × Fin M → ℝ)) (Set.univ : Set ℂ)
    simpa only [μ, Set.univ_prod_univ, measure_univ, ENNReal.toReal_one, one_mul,
      Measure.real, Measure.restrict_apply_univ] using! h
  have hArea : (volume.restrict s).real Set.univ = volume.real s := by
    simp only [Measure.real, Measure.restrict_apply_univ]
  rw [hMass, hArea] at h
  exact h.trans (add_le_add (add_le_add hGap.2.2 (le_refl _)) (le_refl _))

end PeriodicBands

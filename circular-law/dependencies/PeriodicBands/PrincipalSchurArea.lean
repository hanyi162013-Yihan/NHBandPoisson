module

public import PeriodicBands.SchurDeformationGraphVolume
public import PeriodicBands.ShiftedNegativeLogArea
public import PeriodicBands.MiddlePolarNumeratorBudget
public import PeriodicBands.MiddleComparisonMeasurability
public import PeriodicBands.ConditionalDeterminantTail

/-! # The actual principal Schur deformation is measurable and has a uniform planar graph budget -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def principalSchurDeformation {w m : ℕ} (B : Matrix (Fin w) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin w) ℂ) (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    Matrix (Fin w) (Fin w) ℂ :=
  -Matrix.scalar (Fin w) z - B * (E - Matrix.scalar (Fin m) z)⁻¹ * C

theorem principal_schur_deformation_measurable {w m : ℕ}
    (B : Matrix (Fin w) (Fin m) ℂ) (C : Matrix (Fin m) (Fin w) ℂ)
    (E : Matrix (Fin m) (Fin m) ℂ) : Measurable (principalSchurDeformation B C E) := by
  have hScalar (k : ℕ) : Measurable (fun z : ℂ => Matrix.scalar (Fin k) z) := by
    have hEq : (fun z : ℂ => Matrix.scalar (Fin k) z) = (fun z : ℂ => z • (1 : Matrix (Fin k) (Fin k) ℂ)) := by
      funext z
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, hij]
    rw [hEq]
    exact (continuous_id.smul continuous_const).measurable
  have hShift : Measurable (fun z : ℂ => E - Matrix.scalar (Fin m) z) := measurable_const.sub (hScalar m)
  have hInv : Measurable (fun z : ℂ => (E - Matrix.scalar (Fin m) z)⁻¹) := matrix_actual_inverse_measurable.comp hShift
  have hFirst := rectangular_matrix_mul_measurable (fun _ : ℂ => B)
    (fun z => (E - Matrix.scalar (Fin m) z)⁻¹) measurable_const hInv
  have hLast := rectangular_matrix_mul_measurable _ (fun _ : ℂ => C) hFirst measurable_const
  exact (hScalar w).neg.sub hLast

theorem principal_schur_graph_energy_bound {w m : ℕ} (hWM : w ≤ m)
    (B : Matrix (Fin w) (Fin m) ℂ) (C : Matrix (Fin m) (Fin w) ℂ)
    (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) (hE : IsUnit (E - Matrix.scalar (Fin m) z)) :
    graphLogVolume (principalSchurDeformation B C E z) ≤
      matrixFrobeniusSq B / 2 + matrixFrobeniusSq C / 2 + matrixFrobeniusSq E + (w : ℝ) * Real.log 2 +
        ((w : ℝ) / 2 + m) * ‖z‖ ^ 2 + max 0 (-Real.log ‖(E - Matrix.scalar (Fin m) z).det‖) := by
  have hScalar (k : ℕ) : Matrix.scalar (Fin k) z = z • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, hij]
  have hA := graphLogVolume_le_half_energy (-Matrix.scalar (Fin w) z)
  have hANorm : matrixFrobeniusSq (-Matrix.scalar (Fin w) z) = (w : ℝ) * ‖z‖ ^ 2 := by
    rw [hScalar]
    have hNeg : matrixFrobeniusSq (-(z • (1 : Matrix (Fin w) (Fin w) ℂ))) =
        matrixFrobeniusSq (z • (1 : Matrix (Fin w) (Fin w) ℂ)) := by
      simp only [matrixFrobeniusSq, Matrix.neg_apply, norm_neg]
    rw [hNeg, scalar_identity_frobenius_energy]
  change graphLogVolume (-Matrix.scalar (Fin w) z) ≤ matrixFrobeniusSq (-Matrix.scalar (Fin w) z) / 2 at hA
  rw [hANorm] at hA
  have hB := rectangular_graph_volume_energy_le B
  have hC := rectangular_graph_volume_energy_le C
  have hExt := graphLogVolume_le_half_energy (E - Matrix.scalar (Fin m) z)
  change graphLogVolume (E - Matrix.scalar (Fin m) z) ≤ matrixFrobeniusSq (E - Matrix.scalar (Fin m) z) / 2 at hExt
  have hShift := scalar_shift_frobenius_energy_bound E z
  rw [← hScalar m] at hShift
  have hBase := schur_deformation_graph_volume_negative_log_bound hWM (-Matrix.scalar (Fin w) z) B C
    (E - Matrix.scalar (Fin m) z) hE
  change graphLogVolume (principalSchurDeformation B C E z) ≤ _ at hBase
  change rectangularGraphLogVolume B ≤ matrixFrobeniusSq B / 2 at hB
  change rectangularGraphLogVolume C ≤ matrixFrobeniusSq C / 2 at hC
  nlinarith

theorem principal_schur_graph_area_bound {w m : ℕ} (hm : 0 < m) (hWM : w ≤ m)
    (B : Matrix (Fin w) (Fin m) ℂ) (C : Matrix (Fin m) (Fin w) ℂ)
    (E : Matrix (Fin m) (Fin m) ℂ) (s : Set ℂ) (hs : volume s ≠ ∞)
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    IntegrableOn (fun z => graphLogVolume (principalSchurDeformation B C E z)) s ∧
      (∫ z in s, graphLogVolume (principalSchurDeformation B C E z)) ≤
        volume.real s * (matrixFrobeniusSq B / 2 + matrixFrobeniusSq C / 2 + matrixFrobeniusSq E + (w : ℝ) * Real.log 2) +
        ((w : ℝ) / 2 + m) * (∫ z in s, ‖z‖ ^ 2) +
        (m : ℝ) * Real.sqrt (2 * Real.pi * volume.real s) := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let ν := (volume : Measure ℂ).restrict s
  let K := matrixFrobeniusSq B / 2 + matrixFrobeniusSq C / 2 + matrixFrobeniusSq E + (w : ℝ) * Real.log 2
  let L := (w : ℝ) / 2 + m
  let f := fun z => graphLogVolume (principalSchurDeformation B C E z)
  let g := fun z => max 0 (-Real.log ‖(E - Matrix.scalar (Fin m) z).det‖)
  have hNeg := shifted_matrix_negative_log_area_bound hm E s hs
  have hTop : Integrable (fun z : ℂ => K + L * ‖z‖ ^ 2) ν := (integrable_const K).add (hz2.const_mul L)
  have hMajor : Integrable (fun z : ℂ => K + L * ‖z‖ ^ 2 + g z) ν := hTop.add hNeg.1
  have hPoint : ∀ᵐ z ∂ν, f z ≤ K + L * ‖z‖ ^ 2 + g z := by
    filter_upwards [shifted_matrix_isUnit_ae E s] with z hz
    exact principal_schur_graph_energy_bound hWM B C E z hz
  have hf : Measurable f := graphLogVolume_measurable.comp (principal_schur_deformation_measurable B C E)
  have hInt : Integrable f ν := hMajor.mono_nonneg hf.aestronglyMeasurable
    (ae_of_all ν (fun z => graphLogVolume_nonneg _)) hPoint
  refine ⟨hInt, ?_⟩
  have hBound := integral_mono_ae hInt hMajor hPoint
  rw [integral_add hTop hNeg.1, integral_add (integrable_const K) (hz2.const_mul L),
    integral_const, smul_eq_mul, integral_const_mul] at hBound
  have hArea : ν.real Set.univ = volume.real s := by
    simp only [ν, measureReal_def, Measure.restrict_apply_univ]
  rw [hArea] at hBound
  change (∫ z, f z ∂ν) ≤ volume.real s * K + L * (∫ z, ‖z‖ ^ 2 ∂ν) +
    (m : ℝ) * Real.sqrt (2 * Real.pi * volume.real s)
  have hNegBound : (∫ z, g z ∂ν) ≤ (m : ℝ) * Real.sqrt (2 * Real.pi * volume.real s) := hNeg.2
  linarith

end PeriodicBands

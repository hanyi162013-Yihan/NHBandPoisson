module

public import PeriodicBands.ComplexPrincipalSchurMoment
public import PeriodicBands.PrincipalCommonCenter
public import PeriodicBands.RandomPrincipalSchurArea

/-! # The literal common center in the full normalized characteristic potential -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def complexPrincipalLogMeanCenter {w m : ℕ} (θ : Fin w → Fin w → ℂ)
    (B : Matrix (Fin w) (Fin m) ℂ) (C : Matrix (Fin m) (Fin w) ℂ)
    (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) : ℝ :=
  (Real.log ‖(E - Matrix.scalar (Fin m) z).det‖ + complexDenseSquareLogMean θ (principalSchurDeformation B C E z)) / (w + m : ℕ)

theorem complex_principal_log_mean_center_composition_measurable {Ω : Type*} [MeasurableSpace Ω]
    {w m : ℕ} (hw : 0 < w) (hm : 0 < m) (θ : Fin w → Fin w → ℂ)
    (B : Ω → Matrix (Fin w) (Fin m) ℂ) (C : Ω → Matrix (Fin m) (Fin w) ℂ)
    (E : Ω → Matrix (Fin m) (Fin m) ℂ) (z : Ω → ℂ)
    (hB : Measurable B) (hC : Measurable C) (hE : Measurable E) (hz : Measurable z) :
    Measurable (fun q => complexPrincipalLogMeanCenter θ (B q) (C q) (E q) (z q)) := by
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hShift : Measurable (fun q => E q - Matrix.scalar (Fin m) (z q)) :=
    hE.sub ((matrix_scalar_measurable (ι := Fin m)).comp hz)
  have hP := continuous_id.matrix_det.measurable.comp hShift
  have hD := principal_schur_deformation_composition_measurable hw hm B C E z hB hC hE hz
  have hMean := (complex_dense_square_log_mean_measurable θ).comp hD
  exact ((Real.measurable_log.comp hP.norm).add hMean).div_const (w + m : ℕ)

theorem complex_principal_log_mean_center_actual {w m : ℕ} (hw : 0 < w)
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell U)
    (B : Matrix (Fin w) (Fin m) ℂ) (C : Matrix (Fin m) (Fin w) ℂ)
    (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) (hE : IsUnit (E - Matrix.scalar (Fin m) z)) :
    (Real.log (∫ x, ‖(Matrix.fromBlocks (complexRectangularNoise θ x) B C E - Matrix.scalar (Fin w ⊕ Fin m) z).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) / 2) / (w + m : ℕ) =
        complexPrincipalLogMeanCenter θ B C E z := by
  have hp : ‖(E - Matrix.scalar (Fin m) z).det‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hE).ne_zero
  have hM := complex_dense_square_mean_energy_positive hw θ hell hU hθ (principalSchurDeformation B C E z)
  rw [(principal_complex_conditional_second_moment laws θ B C E z hE).2,
    Real.log_mul (pow_ne_zero 2 hp) hM.ne', Real.log_pow]
  unfold complexPrincipalLogMeanCenter complexDenseSquareLogMean
  ring

theorem complex_principal_log_mean_center_success {w m : ℕ}
    (θ : Fin w → Fin w → ℂ) (Z : Matrix (Fin w) (Fin w) ℂ)
    (B : Matrix (Fin w) (Fin m) ℂ) (C : Matrix (Fin m) (Fin w) ℂ)
    (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ)
    (hE : IsUnit (E - Matrix.scalar (Fin m) z)) (hZ : (Z + principalSchurDeformation B C E z).det ≠ 0)
    {k ε : ℝ} (hDeficit : complexDenseSquareLogMean θ (principalSchurDeformation B C E z) -
      Real.log ‖(Z + principalSchurDeformation B C E z).det‖ ≤ k + ε * graphLogVolume (principalSchurDeformation B C E z)) :
    complexPrincipalLogMeanCenter θ B C E z - normalizedLogDet (Matrix.fromBlocks Z B C E) z ≤
      (k + ε * graphLogVolume (principalSchurDeformation B C E z)) / (w + m : ℕ) := by
  rw [principal_normalized_log_det_decomposition Z B C E z hE hZ]
  unfold complexPrincipalLogMeanCenter
  calc
    _ = (complexDenseSquareLogMean θ (principalSchurDeformation B C E z) -
        Real.log ‖(Z + principalSchurDeformation B C E z).det‖) / (w + m : ℕ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hDeficit (Nat.cast_nonneg (w + m))

theorem complex_principal_positive_log_loss_eq {w m : ℕ} (hw : 0 < w)
    (θ : Fin w → Fin w → ℂ) {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U)
    (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell U) (Z : Matrix (Fin w) (Fin w) ℂ)
    (B : Matrix (Fin w) (Fin m) ℂ) (C : Matrix (Fin m) (Fin w) ℂ)
    (E : Matrix (Fin m) (Fin m) ℂ) (z : ℂ)
    (hE : IsUnit (E - Matrix.scalar (Fin m) z)) (hZ : (Z + principalSchurDeformation B C E z).det ≠ 0) :
    max 0 (normalizedLogDet (Matrix.fromBlocks Z B C E) z - complexPrincipalLogMeanCenter θ B C E z) =
      relativePositiveLogEnergy (‖(Z + principalSchurDeformation B C E z).det‖ ^ 2)
        (complexDenseSquareMeanEnergy θ (principalSchurDeformation B C E z)) / (w + m : ℕ) := by
  have hM := complex_dense_square_mean_energy_positive hw θ hell hU hθ (principalSchurDeformation B C E z)
  rw [relative_positive_log_energy_norm_eq hZ hM, principal_normalized_log_det_decomposition Z B C E z hE hZ]
  change max 0 (_ - complexPrincipalLogMeanCenter θ B C E z) =
    max 0 (Real.log ‖(Z + principalSchurDeformation B C E z).det‖ - complexDenseSquareLogMean θ (principalSchurDeformation B C E z)) / (w + m : ℕ)
  unfold complexPrincipalLogMeanCenter
  have hDiff : (Real.log ‖(E - Matrix.scalar (Fin m) z).det‖ + Real.log ‖(Z + principalSchurDeformation B C E z).det‖) / (w + m : ℕ) -
      (Real.log ‖(E - Matrix.scalar (Fin m) z).det‖ + complexDenseSquareLogMean θ (principalSchurDeformation B C E z)) / (w + m : ℕ) =
      (Real.log ‖(Z + principalSchurDeformation B C E z).det‖ - complexDenseSquareLogMean θ (principalSchurDeformation B C E z)) / (w + m : ℕ) := by ring
  rw [hDiff]
  have hN : (0 : ℝ) ≤ (w + m : ℕ) := Nat.cast_nonneg _
  by_cases h : 0 ≤ Real.log ‖(Z + principalSchurDeformation B C E z).det‖ - complexDenseSquareLogMean θ (principalSchurDeformation B C E z)
  · rw [max_eq_right (div_nonneg h hN), max_eq_right h]
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hN), max_eq_left (le_of_not_ge h), zero_div]

end PeriodicBands

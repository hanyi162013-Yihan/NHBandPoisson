module

public import PeriodicBands.ComplexPrincipalReverseLossArea

/-! # The actual full principal-potential reverse loss costs area divided by twice the dimension -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem complex_principal_square_upper_loss_area {w m : ℕ} (hw : 0 < w)
    (laws : Fin w → Fin w → CenteredUnitLaw) (θ : Fin w → Fin w → ℂ)
    {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) (hθ : ∀ i j, ‖θ i j‖ ∈ Set.Icc ell U)
    (B : Matrix (Fin w) (Fin m) ℂ) (C : Matrix (Fin m) (Fin w) ℂ)
    (E : Matrix (Fin m) (Fin m) ℂ) (s : Set ℂ) (hs : volume s ≠ ∞) :
    let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
    let L := fun q : (Fin w → Fin w → ℂ) × ℂ =>
      max 0 (normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ q.1) B C E) q.2 -
        complexPrincipalLogMeanCenter θ B C E q.2)
    Integrable L (μ.prod (volume.restrict s)) ∧
      (∫ q, L q ∂μ.prod (volume.restrict s)) ≤ volume.real s / (2 * (w + m : ℕ)) := by
  letI : Nonempty (Fin w) := Fin.pos_iff_nonempty.mp hw
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let ν := (volume : Measure ℂ).restrict s
  let X := fun x => Matrix.fromBlocks (complexRectangularNoise θ x) B C E
  let L := fun q : (Fin w → Fin w → ℂ) × ℂ => max 0 (normalizedLogDet (X q.1) q.2 - complexPrincipalLogMeanCenter θ B C E q.2)
  let R := fun q : (Fin w → Fin w → ℂ) × ℂ =>
    relativePositiveLogEnergy (‖(complexRectangularNoise θ q.1 + principalSchurDeformation B C E q.2).det‖ ^ 2)
      (complexDenseSquareMeanEnergy θ (principalSchurDeformation B C E q.2))
  have hX : Measurable X :=
    ((complex_rectangular_noise_continuous θ).matrix_fromBlocks continuous_const continuous_const continuous_const).measurable
  have hChar := random_planar_characteristic_ne_zero_finite μ X hX s
  have hExt : ∀ᵐ q ∂μ.prod ν, IsUnit (E - Matrix.scalar (Fin m) q.2) :=
    (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae (shifted_matrix_isUnit_ae E s)
  have hEq : ∀ᵐ q ∂μ.prod ν, L q = R q / (w + m : ℕ) := by
    filter_upwards [hChar, hExt] with q hqChar hqExt
    have hZ : (complexRectangularNoise θ q.1 + principalSchurDeformation B C E q.2).det ≠ 0 := by
      intro hZero
      have hPos : 0 < ‖characteristicDeterminant (Matrix.fromBlocks (complexRectangularNoise θ q.1) B C E) q.2‖ := norm_pos_iff.mpr hqChar
      rw [← norm_det_matrix_minus_shift, principal_shifted_block_det_norm _ B C E q.2 hqExt,
        hZero, norm_zero, mul_zero] at hPos
      linarith
    exact complex_principal_positive_log_loss_eq hw θ hell hU hθ (complexRectangularNoise θ q.1) B C E q.2 hqExt hZ
  have hR := complex_principal_relative_energy_loss_area hw laws θ hell hU hθ B C E s hs
  have hInt : Integrable L (μ.prod ν) := (hR.1.div_const (w + m : ℕ)).congr (hEq.mono (fun _ h => h.symm))
  refine ⟨hInt, ?_⟩
  rw [integral_congr_ae hEq, integral_div]
  have hBound := div_le_div_of_nonneg_right hR.2 (Nat.cast_nonneg (w + m) : (0 : ℝ) ≤ (w + m : ℕ))
  convert hBound using 1 <;> ring

end PeriodicBands

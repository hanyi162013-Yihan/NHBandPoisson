module

public import PeriodicBands.ComplexLindebergTruncatedMoment
public import PeriodicBands.ComplexEntryNearZeroMoment

/-! # Unit complex phases preserve entry hypotheses and the exact Lindeberg remainder budget -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

def rotateComplexEntryLaw (L : CenteredUnitLaw) (u : ℂ) (hu : ‖u‖ = 1) : CenteredUnitLaw where
  law := Measure.map (fun z => u * z) L.law
  probability := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  memLp := by
    apply (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
    exact L.memLp.const_mul u
  centered := by
    change (∫ z, id z ∂Measure.map (fun z => u * z) L.law) = 0
    rw [integral_map (by fun_prop) aestronglyMeasurable_id]
    change (∫ z, u * z ∂L.law) = 0
    rw [integral_const_mul, L.centered, mul_zero]
  variance := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simpa only [norm_mul, hu, one_mul] using L.variance

theorem rotate_complex_entry_measurePreserving (L : CenteredUnitLaw) (u : ℂ) (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z => u * z) L.law (rotateComplexEntryLaw L u hu).law := ⟨by fun_prop, rfl⟩

theorem rotate_complex_entry_second_moment (L : CenteredUnitLaw) (u : ℂ) (hu : ‖u‖ = 1) :
    complexEntrySecondMoment (rotateComplexEntryLaw L u hu) = u ^ 2 * complexEntrySecondMoment L := by
  unfold complexEntrySecondMoment
  change (∫ z, z ^ 2 ∂Measure.map (fun z => u * z) L.law) = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  exact integral_const_mul _ _

theorem rotate_complex_entry_lindeberg_moment (L : CenteredUnitLaw) (u : ℂ) (hu : ‖u‖ = 1) (t : ℝ) :
    complexLindebergMoment (rotateComplexEntryLaw L u hu) t = complexLindebergMoment L t := by
  unfold complexLindebergMoment
  change (∫ z, complexLindebergSquare t z ∂Measure.map (fun z => u * z) L.law) = _
  rw [integral_map (by fun_prop) (complex_lindebergSquare_continuous t).measurable.aestronglyMeasurable]
  simp only [complexLindebergSquare, norm_mul, hu, one_mul]

theorem rotate_complex_entry_near_zero_moment (L : CenteredUnitLaw) (u : ℂ) (hu : ‖u‖ = 1) (α : ℝ) :
    HasFiniteComplexNearZeroMoment (rotateComplexEntryLaw L u hu).law α ↔ HasFiniteComplexNearZeroMoment L.law α := by
  change (∫⁻ z, complexNearZeroLoss z ^ α ∂Measure.map (fun z => u * z) L.law) < ⊤ ↔ _
  rw [lintegral_map (complex_near_zero_loss_measurable.pow_const α) (by fun_prop)]
  simp only [complexNearZeroLoss, norm_mul, hu, one_mul]
  rfl

end PeriodicBands
